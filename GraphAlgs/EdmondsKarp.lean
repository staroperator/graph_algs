import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.FinEnum
import Cslib.Algorithms.Lean.TimeM

structure Network (V : Type) where
  cap : V → V → ℕ
  s : V
  t : V
  s_ne_t : s ≠ t

namespace Network

variable {V : Type} [Fintype V] {N : Network V}

structure Flow (N : Network V) where
  flow : V → V → ℕ
  flow_le_cap : ∀ u v, flow u v ≤ N.cap u v
  flow_in_s : ∀ u, flow u N.s = 0
  flow_out_t : ∀ u, flow N.t u = 0
  flow_balance : ∀ u, u ≠ N.s → u ≠ N.t → ∑ v, flow v u = ∑ v, flow u v

namespace Flow

def «in» (f : N.Flow) (u : V) :=
  ∑ v, f.flow v u

def out (f : N.Flow) (u : V) :=
  ∑ v, f.flow u v

variable {f : N.Flow} {u : V}

theorem in_eq_out (hu : u ≠ N.s) (hu' : u ≠ N.t) : f.in u = f.out u :=
  f.flow_balance _ hu hu'

theorem in_s : f.in N.s = 0 := by
  simp [Flow.in, f.flow_in_s]

theorem out_t : f.out N.t = 0 := by
  simp [Flow.out, f.flow_out_t]

theorem out_s_eq_in_t : f.out N.s = f.in N.t := by
  classical
  have : ∑ u, f.in u = ∑ u, f.out u := by simpa [Flow.in, Flow.out] using Finset.sum_comm
  rw [Fintype.sum_eq_add_sum_compl N.s,
    Finset.sum_eq_add_sum_diff_singleton (i := N.t) (by simp [ne_comm, N.s_ne_t]),
    Fintype.sum_eq_add_sum_compl N.s,
    Finset.sum_eq_add_sum_diff_singleton (i := N.t) (s := {N.s}ᶜ) (by simp [ne_comm, N.s_ne_t]),
    f.in_s, f.out_t, zero_add, zero_add] at this
  suffices h : ∑ u ∈ {N.s}ᶜ \ {N.t}, f.in u = ∑ u ∈ {N.s}ᶜ \ {N.t}, f.out u by simp [h] at this; rw [this]
  apply Finset.sum_congr rfl
  simp +contextual [f.in_eq_out]

def value (f : N.Flow) :=
  f.out N.s

theorem out_s : f.out N.s = f.value := rfl

theorem in_t : f.in N.t = f.value := by
  rw [← f.out_s, f.out_s_eq_in_t]

def IsMaximum (f : N.Flow) :=
  ∀ (g : N.Flow), g.value ≤ f.value

instance : Zero N.Flow := ⟨{
    flow _ _ := 0
    flow_le_cap := by grind
    flow_in_s := by grind
    flow_out_t := by grind
    flow_balance := by grind
  }⟩

theorem value_zero : (0 : N.Flow).value = 0 := by
  simp [value, out, OfNat.ofNat, Zero.zero]

end Flow

structure Cut (N : Network V) where
  sPart : Finset V
  s_mem_sPart : N.s ∈ sPart
  t_notMem_sPart : N.t ∉ sPart

namespace Cut

variable [DecidableEq V] {c : N.Cut}

abbrev tPart (c : N.Cut) := (c.sPart)ᶜ

theorem t_mem_tPart : N.t ∈ c.tPart := Finset.mem_compl.2 c.t_notMem_sPart

theorem s_notMem_tPart : N.s ∉ c.tPart := Finset.notMem_compl.2 c.s_mem_sPart

def value (c : N.Cut) :=
  ∑ i ∈ c.sPart, ∑ j ∈ c.tPart, N.cap i j

def IsMinimum (c : N.Cut) :=
  ∀ (c' : N.Cut), c.value ≤ c'.value

end Cut

theorem Flow.value_across_cut [DecidableEq V] {f : N.Flow} {c : N.Cut} :
    f.value + ∑ i ∈ c.tPart, ∑ j ∈ c.sPart, f.flow i j = ∑ i ∈ c.sPart, ∑ j ∈ c.tPart, f.flow i j := by
  suffices ∑ i ∈ c.sPart, f.out i + ∑ i ∈ c.tPart, ∑ j ∈ c.sPart, f.flow i j
      = ∑ i ∈ c.sPart, f.in i + ∑ i ∈ c.sPart, ∑ j ∈ c.tPart, f.flow i j by
    rw [← Finset.sum_erase_add _ _ c.s_mem_sPart,
      ← Finset.add_sum_erase _ _ c.s_mem_sPart,
      f.out_s, f.in_s, zero_add, add_assoc] at this
    rw [← add_right_inj]
    convert this using 2
    apply Finset.sum_congr rfl
    simp only [Finset.mem_erase, ne_eq, and_imp]
    intro x hx hx'
    rw [f.in_eq_out hx (hx'.ne_of_notMem c.t_notMem_sPart)]
  simp_rw [Flow.out, ← Finset.sum_add_sum_compl c.sPart,
    Flow.in, ← Finset.sum_add_sum_compl c.sPart,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm, add_assoc, add_assoc, add_right_inj, add_comm,
    Finset.sum_comm]

theorem flow_le_cut [DecidableEq V] {f : N.Flow} {c : N.Cut} : f.value ≤ c.value :=
  calc
    f.value ≤ f.value + ∑ i ∈ c.tPart, ∑ j ∈ c.sPart, f.flow i j :=
      le_add_right le_rfl
    _ = ∑ i ∈ c.sPart, ∑ j ∈ c.tPart, f.flow i j := by
      rw [Flow.value_across_cut]
    _ ≤ ∑ i ∈ c.sPart, ∑ j ∈ c.tPart, N.cap i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        f.flow_le_cap _ _
    _ = c.value := rfl

theorem Flow.bddAbove_value : BddAbove (Set.range (Flow.value : N.Flow → ℕ)) := by
  classical
  have c : N.Cut := {
    sPart := {N.s}
    s_mem_sPart := by grind
    t_notMem_sPart := by grind [N.s_ne_t]
  }
  exact ⟨c.value, by simp [upperBounds, flow_le_cut]⟩

variable (N) in
noncomputable def maxflow :=
  ⨆ (f : N.Flow), f.value

theorem Flow.value_le_maxflow {f : N.Flow} : f.value ≤ maxflow N :=
  le_ciSup bddAbove_value f

inductive AugmentPath (f : N.Flow) : V → Type where
| nil : AugmentPath f N.s
| forward {u} : AugmentPath f u → (v : V) → f.flow u v < N.cap u v → AugmentPath f v
| backward {u} : AugmentPath f u → (v : V) → 0 < f.flow v u → AugmentPath f v

namespace AugmentPath

variable [DecidableEq V] {f : N.Flow} {u x y : V} {p : AugmentPath f u} {a : ℕ}

@[grind]
def support : ∀ {u}, AugmentPath f u → Finset V
| _, .nil => {N.s}
| _, .forward p v _ => insert v p.support
| _, .backward p v _ => insert v p.support

@[grind .]
theorem head_mem_support : N.s ∈ p.support := by
  induction p <;> grind

@[grind .]
theorem tail_mem_support : u ∈ p.support := by
  cases p <;> grind

@[grind]
def IsSimple : ∀ {u}, AugmentPath f u → Prop
| _, .nil => True
| _, .forward p v _ => p.IsSimple ∧ v ∉ p.support
| _, .backward p v _ => p.IsSimple ∧ v ∉ p.support

@[grind]
def forwards : ∀ {u}, AugmentPath f u → Finset (V × V)
| _, .nil => ∅
| _, .forward (u := u) p v _ => p.forwards ∪ {(u, v)}
| _, .backward p _ _ => p.forwards

@[grind]
def backwards : ∀ {u}, AugmentPath f u → Finset (V × V)
| _, .nil => ∅
| _, .forward p _ _ => p.backwards
| _, .backward (u := u) p v _ => p.backwards ∪ {(v, u)}

@[grind →]
theorem mem_support_of_mem_forwards (h : (x, y) ∈ p.forwards ) :
    x ∈ p.support ∧ y ∈ p.support := by
  induction p <;> grind

@[grind →]
theorem mem_support_of_mem_backwards (h : (x, y) ∈ p.backwards) :
    x ∈ p.support ∧ y ∈ p.support := by
  induction p <;> grind

@[grind .]
theorem IsSimple.head_notMem_forwards (hp : p.IsSimple) :
    (x, N.s) ∉ p.forwards := by
  induction p <;> grind

@[grind .]
theorem IsSimple.head_notMem_backwards (hp : p.IsSimple) :
    (N.s, x) ∉ p.backwards := by
  induction p <;> grind

@[grind .]
theorem IsSimple.tail_notMem_forwards (hp : p.IsSimple) :
    (u, x) ∉ p.forwards := by
  cases p <;> grind

@[grind .]
theorem IsSimple.tail_notMem_backwards (hp : p.IsSimple) :
    (x, u) ∉ p.backwards := by
  cases p <;> grind

theorem exists_prev (hx : x ∈ p.support) (hx' : x ≠ N.s) :
    ∃ y, (y, x) ∈ p.forwards ∨ (x, y) ∈ p.backwards := by
  induction p <;> grind

theorem IsSimple.prev_unique {z} (hp : p.IsSimple) (h : (y, x) ∈ p.forwards) :
    (z, x) ∈ p.forwards ↔ z = y := by
  induction p <;> grind

theorem IsSimple.prev_unique' {z} (hp : p.IsSimple) (h : (y, x) ∈ p.forwards) :
    (x, z) ∉ p.backwards := by
  induction p <;> grind

theorem IsSimple.prev_unique'' {z} (hp : p.IsSimple) (h : (x, y) ∈ p.backwards) :
    (z, x) ∉ p.forwards := by
  induction p <;> grind

theorem IsSimple.prev_unique''' {z} (hp : p.IsSimple) (h : (x, y) ∈ p.backwards) :
    (x, z) ∈ p.backwards ↔ z = y := by
  induction p <;> grind

theorem exists_succ (hx : x ∈ p.support) (hx' : x ≠ u) :
    ∃ y, (x, y) ∈ p.forwards ∨ (y, x) ∈ p.backwards := by
  induction p <;> simp [support] at hx <;> simp [forwards, backwards] <;> grind

theorem IsSimple.succ_unique {z} (hp : p.IsSimple) (h : (x, y) ∈ p.forwards) :
    (x, z) ∈ p.forwards ↔ z = y := by
  induction p <;> grind

theorem IsSimple.succ_unique' {z} (hp : p.IsSimple) (h : (x, y) ∈ p.forwards) :
    (z, x) ∉ p.backwards := by
  induction p <;> grind

theorem IsSimple.succ_unique'' {z} (hp : p.IsSimple) (h : (y, x) ∈ p.backwards) :
    (x, z) ∉ p.forwards := by
  induction p <;> grind

theorem IsSimple.succ_unique''' {z} (hp : p.IsSimple) (h : (y, x) ∈ p.backwards) :
    (z, x) ∈ p.backwards ↔ z = y := by
  induction p <;> grind

theorem exists_simple_of_mem_support {v} (p : AugmentPath f u) (hv : v ∈ p.support) :
    ∃ (q : AugmentPath f v), q.IsSimple ∧ q.support ⊆ p.support := by
  induction p generalizing v with
  | nil =>
    simp only [support, Finset.mem_singleton] at hv
    subst hv
    exists .nil
  | forward p w hw ih =>
    simp only [support, Finset.mem_insert] at hv
    by_cases hv' : v ∈ p.support
    · grind
    · simp only [hv', or_false] at hv
      subst hv
      rcases ih tail_mem_support with ⟨q, hq, hq'⟩
      exists q.forward v hw
      grind
  | backward p w hw ih =>
    simp only [support, Finset.mem_insert] at hv
    by_cases hv' : v ∈ p.support
    · grind
    · simp only [hv', or_false] at hv
      subst hv
      rcases ih tail_mem_support with ⟨q, hq, hq'⟩
      exists q.backward v hw
      grind

theorem exists_simple (p : AugmentPath f u) : ∃ (q : AugmentPath f u), q.IsSimple := by
  grind [exists_simple_of_mem_support p tail_mem_support]

@[grind]
def CanAugment : ∀ {u}, AugmentPath f u → ℕ → Prop
| _, .nil, _ => True
| _, .forward (u := u) p v _, a => p.CanAugment a ∧ f.flow u v + a ≤ N.cap u v
| _, .backward (u := u) p v _, a => p.CanAugment a ∧ a ≤ f.flow v u

omit [DecidableEq V] in
theorem canAugment_one : p.CanAugment 1 := by
  induction p <;> grind

@[grind →]
theorem CanAugment.flow_add_le_cap (hp : p.CanAugment a) (h : (x, y) ∈ p.forwards) :
    f.flow x y + a ≤ N.cap x y := by
  induction p with simp [forwards] at h <;> simp [CanAugment] at hp
  | forward _ _ _ ih =>
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hp.2
    · exact ih hp.1 h
  | backward _ _ _ ih =>
    exact ih hp.1 h

@[grind →]
theorem CanAugment.le_flow (hp : p.CanAugment a) (h : (x, y) ∈ p.backwards) :
    a ≤ f.flow x y := by
  induction p with simp [backwards] at h <;> simp [CanAugment] at hp
  | forward _ _ _ ih =>
    exact ih hp.1 h
  | backward _ _ _ ih =>
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hp.2
    · exact ih hp.1 h

omit [DecidableEq V] in
theorem CanAugment.mono {b} (hp : p.CanAugment a) (h : b ≤ a) :
    p.CanAugment b := by
  induction p <;> grind

inductive PrefixOf (p : AugmentPath f u) : ∀ {v}, AugmentPath f v → Prop
| refl : PrefixOf p p
| forward {v w hw} {q : AugmentPath f v} : PrefixOf p q → PrefixOf p (q.forward w hw)
| backward {v w hw} {q : AugmentPath f v} : PrefixOf p q → PrefixOf p (q.backward w hw)

theorem exists_prefix_of_mem_support (hx : x ∈ p.support) :
    ∃ (p' : AugmentPath f x), PrefixOf p' p := by
  induction p with simp [support] at hx
  | nil =>
    subst hx
    exact ⟨_, .refl⟩
  | forward _ _ _ ih =>
    rcases hx with rfl | hx
    · exact ⟨_, .refl⟩
    · rcases ih hx with ⟨p', hp'⟩
      exact ⟨_, .forward hp'⟩
  | backward _ _ _ ih =>
    rcases hx with rfl | hx
    · exact ⟨_, .refl⟩
    · rcases ih hx with ⟨p', hp'⟩
      exact ⟨_, .backward hp'⟩

theorem IsSimple.prefix {v} {q : AugmentPath f v} (hp : p.IsSimple) (h : q.PrefixOf p) : q.IsSimple := by
  induction h <;> grind

omit [DecidableEq V] in
theorem CanAugment.prefix {v a} {q : AugmentPath f v} (hp : p.CanAugment a) (h : q.PrefixOf p) : q.CanAugment a := by
  induction h <;> grind

end AugmentPath

@[simps]
def Flow.apply [DecidableEq V] (f : N.Flow) (p : AugmentPath f N.t) (a : ℕ) (hp : p.IsSimple) (hp' : p.CanAugment a) : N.Flow where
  flow x y :=
    f.flow x y + (if (x, y) ∈ p.forwards then a else 0)
      - if (x, y) ∈ p.backwards then a else 0
  flow_le_cap x y := by
    split_ifs
    on_goal 2 =>
      rw [Nat.sub_zero]
      apply hp'.flow_add_le_cap
      assumption
    all_goals grind [f.flow_le_cap x y]
  flow_in_s x := by
    simp [hp.head_notMem_forwards, f.flow_in_s]
  flow_out_t x := by
    simp [hp.tail_notMem_forwards, f.flow_out_t]
  flow_balance x hx₁ hx₂ := by
    rw [Finset.sum_tsub_distrib, Finset.sum_tsub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    · by_cases hx₃ : x ∈ p.support
      · rcases AugmentPath.exists_prev hx₃ hx₁ with ⟨y, (hy | hy)⟩
        · simp [hp.prev_unique hy, hp.prev_unique' hy]
          rcases AugmentPath.exists_succ hx₃ hx₂ with ⟨z, (hz | hz)⟩
          · simp [hp.succ_unique hz, hp.succ_unique' hz,
              f.flow_balance _ hx₁ hx₂]
          · simp [hp.succ_unique'' hz, hp.succ_unique''' hz,
              f.flow_balance _ hx₁ hx₂]
        · simp [hp.prev_unique'' hy, hp.prev_unique''' hy]
          rcases AugmentPath.exists_succ hx₃ hx₂ with ⟨z, (hz | hz)⟩
          · simp [hp.succ_unique hz, hp.succ_unique' hz,
              f.flow_balance _ hx₁ hx₂]
          · simp [hp.succ_unique'' hz, hp.succ_unique''' hz,
              f.flow_balance _ hx₁ hx₂]
      · have : ∀ y, (x, y) ∉ p.forwards := fun y hy => hx₃ (p.mem_support_of_mem_forwards hy).1
        have : ∀ y, (x, y) ∉ p.backwards := fun y hy => hx₃ (p.mem_support_of_mem_backwards hy).1
        have : ∀ y, (y, x) ∉ p.forwards := fun y hy => hx₃ (p.mem_support_of_mem_forwards hy).2
        have : ∀ y, (y, x) ∉ p.backwards := fun y hy => hx₃ (p.mem_support_of_mem_backwards hy).2
        simp [*, f.flow_balance _ hx₁ hx₂]
    · grind
    · grind

theorem Flow.value_apply [DecidableEq V] {f : N.Flow} {p a hp hp'} :
    (f.apply p a hp hp').value = f.value + a := by
  simp [value, out, apply]
  rw [Finset.sum_tsub_distrib, Finset.sum_add_distrib]
  · rcases AugmentPath.exists_succ p.head_mem_support N.s_ne_t with ⟨z, (hz | hz)⟩
    · simp [hp.succ_unique hz, hp.head_notMem_backwards]
    · simp [hp.succ_unique'' hz, hp.head_notMem_backwards]
      simpa [f.flow_in_s] using hp'.le_flow hz
  · grind

lemma maxflow_mincut_tfae [DecidableEq V] {f : N.Flow} :
    List.TFAE [
      f.IsMaximum,
      IsEmpty (AugmentPath f N.t),
      ∃ (c : N.Cut), f.value = c.value
    ] := by
  classical
  tfae_have 1 → 2 := by
    intro hf
    by_contra! ⟨p⟩
    rcases p.exists_simple with ⟨q, hq⟩
    specialize hf (f.apply q 1 hq q.canAugment_one)
    simp [Flow.value_apply] at hf
  tfae_have 2 → 3 := by
    intro h
    let c : N.Cut := {
      sPart := {u | Nonempty (AugmentPath f u)}
      s_mem_sPart := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨.nil⟩
      t_notMem_sPart := by
        grind [not_nonempty_iff]
    }
    have hc : ∀ i ∈ c.sPart, ∀ j ∈ c.tPart, f.flow i j = N.cap i j := by
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, c] at hi hj
      rcases hi with ⟨p⟩
      by_contra h
      apply lt_of_le_of_ne (f.flow_le_cap i j) at h
      exact hj ⟨p.forward j h⟩
    have hc' : ∀ i ∈ c.tPart, ∀ j ∈ c.sPart, f.flow i j = 0 := by
      intro i hi j hj
      simp [c] at hi hj
      rcases hj with ⟨p⟩
      by_contra h
      rw [← ne_eq, ← pos_iff_ne_zero] at h
      exact hi.elim (p.backward i h)
    exists c
    have := f.value_across_cut (c := c)
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hc i hi j hj,
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => hc' i hi j hj,
      add_zero] at this
    exact this
  tfae_have 3 → 1 := by
    intro ⟨c, hc⟩ g
    simpa [hc] using flow_le_cut
  tfae_finish

variable (N) in
theorem exists_maxflow : ∃ (f : N.Flow), f.IsMaximum := by
  classical
  have f : N.Flow := 0
  induction hn : maxflow N - f.value using Nat.strong_induction_on generalizing f with | _ n ih
  subst hn
  rcases isEmpty_or_nonempty (AugmentPath f N.t) with h | ⟨⟨p⟩⟩
  · exact ⟨f, (maxflow_mincut_tfae.out 1 0).1 h⟩
  · rcases p.exists_simple with ⟨q, hq⟩
    refine ih _ ?_ (f.apply q 1 hq q.canAugment_one) rfl
    grind [Flow.value_apply, Flow.value_le_maxflow]

variable (N) in
theorem exists_maxflow_mincut [DecidableEq V] :
    ∃ (f : N.Flow) (c : N.Cut), f.IsMaximum ∧ c.IsMinimum ∧ f.value = c.value := by
  rcases exists_maxflow N with ⟨f, hf⟩
  rcases (maxflow_mincut_tfae.out 0 2).1 hf with ⟨c, hc⟩
  refine ⟨f, c, hf, fun c' => ?_, hc⟩
  rw [← hc]
  exact flow_le_cut

namespace AugmentPath

variable [DecidableEq V] {f : N.Flow} {u v w : V} {p : AugmentPath f u} {a : ℕ}

@[grind]
def length : ∀ {u}, AugmentPath f u → ℕ
| _, .nil => 0
| _, .forward p _ _ => p.length + 1
| _, .backward p _ _ => p.length + 1

theorem IsSimple.length_lt_card_support (hp : p.IsSimple) : p.length < p.support.card := by
  induction p <;> grind

theorem IsSimple.length_lt_card (hp : p.IsSimple) : p.length < Fintype.card V :=
  hp.length_lt_card_support.trans_le (Finset.card_le_univ _)

omit [DecidableEq V] in
theorem PrefixOf.length_le_length {q : AugmentPath f v} (h : p.PrefixOf q) : p.length ≤ q.length := by
  induction h <;> grind

omit [DecidableEq V] in
theorem exists_prefix_length_eq :
    ∀ n ≤ p.length, ∃ (v : V) (q : AugmentPath f v), q.PrefixOf p ∧ q.length = n := by
  intro n hn
  induction p with
  | nil =>
    exists N.s, .nil, .refl
    grind
  | forward p v _ ih =>
    simp only [length, Nat.le_add_one_iff] at hn
    rcases hn with hn | rfl
    · rcases ih hn with ⟨v, q, hq, rfl⟩
      exists v, q, .forward hq
    · refine ⟨_, _, .refl, ?_⟩
      grind
  | backward p v _ ih =>
    simp only [length, Nat.le_add_one_iff] at hn
    rcases hn with hn | rfl
    · rcases ih hn with ⟨v, q, hq, rfl⟩
      exists v, q, .backward hq
    · refine ⟨_, _, .refl, ?_⟩
      grind

noncomputable def _root_.Network.Flow.dist (f : N.Flow) (u : V) : ℕ∞ :=
  ⨅ (p : AugmentPath f u), p.length

omit [DecidableEq V] in
theorem _root_.Network.Flow.dist_eq_zero_iff : f.dist u = 0 ↔ u = N.s := by
  simp only [Flow.dist, ENat.iInf_eq_zero, Nat.cast_eq_zero]
  constructor
  · intro ⟨p, hp⟩
    cases p <;> grind
  · rintro rfl
    exists .nil

omit [DecidableEq V] in
theorem _root_.Network.Flow.dist_eq_top_iff : f.dist u = ⊤ ↔ IsEmpty (AugmentPath f u) := by
  simp [Flow.dist, isEmpty_iff]

omit [DecidableEq V] in
theorem _root_.Network.Flow.dist_s : f.dist N.s = 0 := by
  simp [Flow.dist_eq_zero_iff]

omit [DecidableEq V] in
theorem dist_le_length : f.dist u ≤ p.length :=
  iInf_le _ p

theorem dist_le_of_mem_support (hv : v ∈ p.support) : f.dist v ≤ p.length := by
  rcases exists_prefix_of_mem_support hv with ⟨q, hq⟩
  exact q.dist_le_length.trans (ENat.coe_le_coe.2 hq.length_le_length)

def IsShortest (p : AugmentPath f u) :=
  ∀ (q : AugmentPath f u), p.length ≤ q.length

omit [DecidableEq V] in
theorem isShortest_iff_dist_eq : p.IsShortest ↔ f.dist u = p.length := by
  constructor
  · intro h
    apply p.dist_le_length.antisymm
    exact le_iInf fun q => ENat.coe_le_coe.2 (h q)
  · intro h q
    rw [← ENat.coe_le_coe, ← h]
    exact q.dist_le_length

alias ⟨IsShortest.dist_eq, _⟩ := isShortest_iff_dist_eq

omit [DecidableEq V] in
@[grind →]
theorem IsShortest.of_forward {hv} (hp : (p.forward v hv).IsShortest) : p.IsShortest := by
  intro q
  grind [hp (q.forward v hv)]

omit [DecidableEq V] in
@[grind →]
theorem IsShortest.of_backward {hv} (hp : (p.backward v hv).IsShortest) : p.IsShortest := by
  intro q
  grind [hp (q.backward v hv)]

omit [DecidableEq V] in
theorem IsShortest.of_prefix {q : AugmentPath f v} (hp : p.IsShortest) (h : q.PrefixOf p) : q.IsShortest := by
  induction h <;> grind

theorem IsShortest.isSimple (hp : p.IsShortest) : IsSimple p := by
  induction p with
  | nil => grind
  | forward p v _ ih =>
    by_cases hv : v ∈ p.support
    · rcases exists_prefix_of_mem_support hv with ⟨q, hq⟩
      grind [hp q, hq.length_le_length]
    · exact ⟨ih (.of_forward hp), hv⟩
  | backward p v _ ih =>
    by_cases hv : v ∈ p.support
    · rcases exists_prefix_of_mem_support hv with ⟨q, hq⟩
      grind [hp q, hq.length_le_length]
    · exact ⟨ih (.of_backward hp), hv⟩

omit [DecidableEq V] in
theorem _root_.Network.Flow.exists_shortest_of_dist_lt_top (u : V) (h : f.dist u < ⊤) : ∃ (p : AugmentPath f u), p.IsShortest := by
  haveI := ENat.iInf_coe_lt_top.1 h
  rcases ENat.exists_eq_iInf fun p : AugmentPath f u => p.length with ⟨p, hp⟩
  refine ⟨p, fun q => ?_⟩
  rw [← ENat.coe_le_coe, hp]
  exact iInf_le _ _

omit [DecidableEq V] in
theorem _root_.Network.Flow.dist_lt_card_of_lt_top (h : f.dist u < ⊤) : f.dist u < Fintype.card V := by
  classical
  rcases f.exists_shortest_of_dist_lt_top u h with ⟨p, hp⟩
  apply (iInf_le _ p).trans_lt
  rw [ENat.coe_lt_coe]
  apply hp.isSimple.length_lt_card_support.trans_le
  exact Finset.card_le_univ _

omit [DecidableEq V] in
theorem _root_.Network.Flow.exists_dist_le_of_dist_lt_top (h : f.dist u < ⊤) :
    ∀ d ≤ f.dist u, ∃ v, f.dist v = d := by
  intro d hd
  have := hd.trans_lt h
  rw [lt_top_iff_ne_top, ENat.ne_top_iff_exists] at this
  rcases this with ⟨d, rfl⟩
  rcases f.exists_shortest_of_dist_lt_top u h with ⟨p, hp⟩
  rw [hp.dist_eq, ENat.coe_le_coe] at hd
  rcases p.exists_prefix_length_eq _ hd with ⟨v, q, h, hq⟩
  exists v
  rw [(hp.of_prefix h).dist_eq, hq]

theorem IsShortest.dist_eq_of_mem_forwards (hp : p.IsShortest) (h : (v, w) ∈ p.forwards) :
    f.dist w = f.dist v + 1 := by
  induction p with
  | nil | backward => grind
  | forward p v ih =>
    simp only [forwards, Finset.union_singleton, Finset.mem_insert, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rw [hp.dist_eq, hp.of_forward.dist_eq]
      simp [length]
    · grind

theorem IsShortest.dist_eq_of_mem_backwards (hp : p.IsShortest) (h : (v, w) ∈ p.backwards) :
    f.dist v = f.dist w + 1 := by
  induction p with
  | nil | forward => grind
  | backward p v ih =>
    simp only [backwards, Finset.union_singleton, Finset.mem_insert, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rw [hp.dist_eq, hp.of_backward.dist_eq]
      simp [length]
    · grind

omit [DecidableEq V] in
theorem _root_.Network.Flow.dist_le_dist_add_one_of_forward (h : f.flow u v < N.cap u v) :
    f.dist v ≤ f.dist u + 1 := by
  rw [← tsub_le_iff_right]
  refine le_iInf fun r => ?_
  rw [tsub_le_iff_right]
  refine iInf_le_of_le (r.forward v ?_) ?_
  · grind
  · simp [length]

omit [DecidableEq V] in
theorem _root_.Network.Flow.dist_le_dist_add_one_of_backward (h : 0 < f.flow v u) :
    f.dist v ≤ f.dist u + 1 := by
  rw [← tsub_le_iff_right]
  refine le_iInf fun r => ?_
  rw [tsub_le_iff_right]
  refine iInf_le_of_le (r.backward v ?_) ?_
  · grind
  · simp [length]

theorem IsShortest.dist_le_dist_apply {p : AugmentPath f N.t} (hp : p.IsShortest) (hp' : p.CanAugment a) :
    f.dist v ≤ (f.apply p a hp.isSimple hp').dist v := by
  refine le_iInf fun q => ?_
  induction q with
  | nil => simp [Flow.dist_s]
  | @forward u q v huv ih =>
    apply (add_le_add_left ih 1).trans'
    by_cases h : (u, v) ∈ p.backwards
    · rw [hp.dist_eq_of_mem_backwards h]
      exact le_add_of_le_left le_self_add
    · simp only [Flow.apply_flow, h, ↓reduceIte, tsub_zero] at huv
      exact f.dist_le_dist_add_one_of_forward (by grind)
  | @backward u q v huv ih =>
    apply (add_le_add_left ih 1).trans'
    by_cases h : (v, u) ∈ p.forwards
    · rw [hp.dist_eq_of_mem_forwards h]
      exact le_add_of_le_left le_self_add
    · simp only [Flow.apply_flow, h, ↓reduceIte, add_zero, tsub_pos_iff_lt] at huv
      exact f.dist_le_dist_add_one_of_backward (by grind)

@[grind]
def HasBottleneck : ∀ {u}, AugmentPath f u → ℕ → Prop
| _, .nil, _ => False
| _, .forward (u := u) p v _, a => p.HasBottleneck a ∨ f.flow u v + a = N.cap u v
| _, .backward (u := u) p v _, a => p.HasBottleneck a ∨ f.flow v u = a

def ForwardCritical (p : AugmentPath f u) (a : ℕ) (v w : V) :=
  (v, w) ∈ p.forwards ∧ f.flow v w + a = N.cap v w

def BackwardCritical (p : AugmentPath f u) (a : ℕ) (v w : V) :=
  (v, w) ∈ p.backwards ∧ f.flow v w = a

theorem hasBottleneck_iff :
    p.HasBottleneck a ↔ ∃ v w, ForwardCritical p a v w ∨ BackwardCritical p a v w := by
  simp only [ForwardCritical, BackwardCritical]
  induction p <;> grind

end AugmentPath

variable [DecidableEq V] {n : ℕ}

structure EdmondsKarpSeq (N : Network V) (n : ℕ) where
  f : Fin (n + 1) → N.Flow
  p : (i : Fin n) → AugmentPath (f i.castSucc) N.t
  a : Fin n → ℕ
  a_pos : ∀ i, 0 < a i
  isShortest : ∀ i, (p i).IsShortest
  canAugment : ∀ i, (p i).CanAugment (a i)
  hasBottleneck : ∀ i, (p i).HasBottleneck (a i)
  f_succ : ∀ i, f i.succ = (f i.castSucc).apply (p i) (a i) (isShortest i).isSimple (canAugment i)

namespace EdmondsKarpSeq

variable {seq : EdmondsKarpSeq N n} {u v : V}

theorem dist_mono {i j : Fin (n + 1)} : i ≤ j → (seq.f i).dist u ≤ (seq.f j).dist u := by
  intro h
  induction j using Fin.induction with
  | zero => grind
  | succ j ih =>
    rw [le_iff_eq_or_lt, ← Fin.le_castSucc_iff] at h
    rcases h with rfl | h
    · rfl
    · apply (ih h).trans
      rw [seq.f_succ]
      apply (seq.isShortest j).dist_le_dist_apply

theorem dist_add_two_le_dist_of_forwardCritical {i k : Fin n}
    (h : i < k) (hi : (seq.p i).ForwardCritical (seq.a i) u v)
    (hk : (seq.p k).ForwardCritical (seq.a k) u v) :
    (seq.f i.castSucc).dist u + 2 ≤ (seq.f k.castSucc).dist u := by
  suffices ∃ j, i ≤ j ∧ j ≤ k ∧ (u, v) ∈ (seq.p j).backwards by
    rcases this with ⟨j, hij, hjk, hj⟩
    apply (dist_mono (Fin.castSucc_le_castSucc_iff.2 hjk)).trans'
    rw [(seq.isShortest j).dist_eq_of_mem_backwards hj]
    apply (add_le_add_left (dist_mono (Fin.castSucc_le_castSucc_iff.2 hij)) _).trans'
    rw [(seq.isShortest i).dist_eq_of_mem_forwards hi.1, add_assoc, one_add_one_eq_two,
      ENat.add_le_add_iff_right (by simp)]
  by_contra! h₁
  have h₂ : ∀ j, i < j → j ≤ k → (seq.f j.castSucc).flow u v = N.cap u v := by
    intro j hj hj'
    have : 0 < n := by grind
    rw [← Nat.exists_eq_add_one] at this
    rcases this with ⟨n, rfl⟩
    induction j using Fin.inductionOn with
    | zero => simp at hj
    | succ j ih =>
      apply (Flow.flow_le_cap _ _ _).antisymm
      rw [Fin.castSucc_succ, seq.f_succ, Flow.apply_flow]
      rw [← Fin.le_castSucc_iff] at hj
      specialize h₁ j.castSucc hj ((Fin.castSucc_le_succ _).trans hj')
      simp only [h₁, ↓reduceIte, tsub_zero]
      rw [le_iff_eq_or_lt] at hj
      rcases hj with rfl | hj
      · simp [hi.1, hi.2]
      · simp [ih hj ((Fin.castSucc_le_succ _).trans hj')]
  specialize h₂ k h le_rfl
  rw [← hk.2] at h₂
  grind [seq.a_pos k]

theorem dist_add_two_le_dist_of_backwardCritical {i k : Fin n}
    (h : i < k) (hi : (seq.p i).BackwardCritical (seq.a i) u v)
    (hk : (seq.p k).BackwardCritical (seq.a k) u v) :
    (seq.f i.castSucc).dist v + 2 ≤ (seq.f k.castSucc).dist v := by
  suffices ∃ j, i ≤ j ∧ j ≤ k ∧ (u, v) ∈ (seq.p j).forwards by
    rcases this with ⟨j, hij, hjk, hj⟩
    apply (dist_mono (Fin.castSucc_le_castSucc_iff.2 hjk)).trans'
    rw [(seq.isShortest j).dist_eq_of_mem_forwards hj]
    apply (add_le_add_left (dist_mono (Fin.castSucc_le_castSucc_iff.2 hij)) _).trans'
    rw [(seq.isShortest i).dist_eq_of_mem_backwards hi.1, add_assoc, one_add_one_eq_two,
      ENat.add_le_add_iff_right (by simp)]
  by_contra! h₁
  have h₂ : ∀ j, i < j → j ≤ k → (seq.f j.castSucc).flow u v = 0 := by
    intro j hj hj'
    have : 0 < n := by grind
    rw [← Nat.exists_eq_add_one] at this
    rcases this with ⟨n, rfl⟩
    induction j using Fin.inductionOn with
    | zero => simp at hj
    | succ j ih =>
      rw [Fin.castSucc_succ, seq.f_succ, Flow.apply_flow]
      rw [← Fin.le_castSucc_iff] at hj
      specialize h₁ j.castSucc hj ((Fin.castSucc_le_succ _).trans hj')
      simp only [h₁, ↓reduceIte, add_zero]
      rw [le_iff_eq_or_lt] at hj
      rcases hj with rfl | hj
      · simp [hi.1, hi.2]
      · simp [ih hj ((Fin.castSucc_le_succ _).trans hj')]
  specialize h₂ k h le_rfl
  rw [hk.2] at h₂
  grind [seq.a_pos k]

theorem card_forwardCritical_le {s : Finset (Fin n)}
    (hs : ∀ i ∈ s, (seq.p i).ForwardCritical (seq.a i) u v) :
    2 * s.card ≤ Fintype.card V := by
  by_cases hs' : s.Nonempty
  · suffices ∃ i ∈ s, (2 * s.card : ℕ) ≤ (seq.f i.castSucc).dist u + 2 by
      rcases this with ⟨i, hi, this⟩
      apply hs at hi
      rw [← ENat.coe_le_coe]
      grw [this]
      rw [← one_add_one_eq_two, ← add_assoc, ← (seq.isShortest i).dist_eq_of_mem_forwards hi.1]
      grw [AugmentPath.dist_le_of_mem_support (AugmentPath.mem_support_of_mem_forwards hi.1).2]
      norm_cast
      rw [Nat.add_one_le_iff]
      exact (seq.isShortest i).isSimple.length_lt_card
    induction s using Finset.induction_on_max with
    | h0 => simp at hs'
    | step i s hi ih =>
      exists i, by simp
      by_cases hs'' : s.Nonempty
      · rcases ih (by grind) hs'' with ⟨j, hj, hj'⟩
        rw [Finset.card_insert_of_notMem (by grind)]
        simp only [Nat.mul_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ne_eq,
          ENat.ofNat_ne_top, not_false_eq_true, add_le_add_iff_left_of_ne_top]
        apply hj'.trans
        exact dist_add_two_le_dist_of_forwardCritical (hi _ hj) (hs _ (by simp [hj])) (hs _ (by simp))
      · simp only [Finset.not_nonempty_iff_eq_empty] at hs''
        subst hs''
        simp
  · simp only [Finset.not_nonempty_iff_eq_empty] at hs'
    subst hs'
    simp

theorem card_backwardCritical_le {s : Finset (Fin n)}
    (hs : ∀ i ∈ s, (seq.p i).BackwardCritical (seq.a i) u v) :
    2 * s.card ≤ Fintype.card V := by
  by_cases hs' : s.Nonempty
  · suffices ∃ i ∈ s, (2 * s.card : ℕ) ≤ (seq.f i.castSucc).dist v + 2 by
      rcases this with ⟨i, hi, this⟩
      apply hs at hi
      rw [← ENat.coe_le_coe]
      grw [this]
      rw [← one_add_one_eq_two, ← add_assoc, ← (seq.isShortest i).dist_eq_of_mem_backwards hi.1]
      grw [AugmentPath.dist_le_of_mem_support (AugmentPath.mem_support_of_mem_backwards hi.1).1]
      norm_cast
      rw [Nat.add_one_le_iff]
      exact (seq.isShortest i).isSimple.length_lt_card
    induction s using Finset.induction_on_max with
    | h0 => simp at hs'
    | step i s hi ih =>
      exists i, by simp
      by_cases hs'' : s.Nonempty
      · rcases ih (by grind) hs'' with ⟨j, hj, hj'⟩
        rw [Finset.card_insert_of_notMem (by grind)]
        simp only [Nat.mul_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ne_eq,
          ENat.ofNat_ne_top, not_false_eq_true, add_le_add_iff_left_of_ne_top]
        apply hj'.trans
        exact dist_add_two_le_dist_of_backwardCritical (hi _ hj) (hs _ (by simp [hj])) (hs _ (by simp))
      · simp only [Finset.not_nonempty_iff_eq_empty] at hs''
        subst hs''
        simp
  · simp only [Finset.not_nonempty_iff_eq_empty] at hs'
    subst hs'
    simp

theorem n_le_v_cubic (seq : EdmondsKarpSeq N n) : n ≤ Fintype.card V ^ 3 := by
  classical
  rw [← Nat.mul_le_mul_left_iff (k := 2) (by simp)]
  calc
    _ ≤ 2 * (Finset.univ.biUnion fun u : V => Finset.univ.biUnion fun v : V =>
        {i | (seq.p i).ForwardCritical (seq.a i) u v
          ∨ (seq.p i).BackwardCritical (seq.a i) u v}).card := by
      conv_lhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
      gcongr
      rintro i -
      simpa [AugmentPath.hasBottleneck_iff] using seq.hasBottleneck i
    _ ≤ 2 * ∑ u, ∑ v, (Finset.card {i | (seq.p i).ForwardCritical (seq.a i) u v}
        + Finset.card {i | (seq.p i).BackwardCritical (seq.a i) u v}) := by
      grw [Finset.card_biUnion_le]
      gcongr
      grw [Finset.card_biUnion_le]
      gcongr
      grw [Finset.filter_or, Finset.card_union_le]
    _ ≤ ∑ u, ∑ v, Fintype.card V + ∑ u, ∑ v, Fintype.card V := by
      simp_rw [Finset.mul_sum, Nat.mul_add, Finset.sum_add_distrib]
      gcongr
      · exact card_forwardCritical_le fun _ hi => (Finset.mem_filter.1 hi).2
      · exact card_backwardCritical_le fun _ hi => (Finset.mem_filter.1 hi).2
    _ = _ := by
      simp [← two_mul, pow_three]

end EdmondsKarpSeq

variable {f : N.Flow} {u} {p : AugmentPath f u} {hp : 0 < p.length}

@[grind]
def AugmentPath.bottleneck : ∀ {u} (p : AugmentPath f u), 0 < p.length → ℕ
| _, .nil, _ => False.elim (by grind)
| _, .forward .nil u _, _ => N.cap N.s u - f.flow N.s u
| _, .backward .nil u _, _ => False.elim (by grind [f.flow_in_s])
| _, .forward (u := u) (p@(.forward _ _ _)) v _, _
| _, .forward (u := u) (p@(.backward _ _ _)) v _, _ =>
  min (p.bottleneck (by grind)) (N.cap u v - f.flow u v)
| _, .backward (u := u) (p@(.forward _ _ _)) v _, _
| _, .backward (u := u) (p@(.backward _ _ _)) v _, _ =>
  min (p.bottleneck (by grind)) (f.flow v u)

omit [DecidableEq V] in
theorem AugmentPath.bottleneck_pos : 0 < p.bottleneck hp := by
  induction p with
  | nil => grind
  | forward p => cases p <;> grind
  | backward p => cases p <;> grind

omit [DecidableEq V] in
theorem AugmentPath.canAugment_bottleneck : p.CanAugment (p.bottleneck hp) := by
  suffices ∀ a ≤ p.bottleneck hp, p.CanAugment a by
    exact this _ le_rfl
  induction p with
  | nil => grind
  | forward p => cases p <;> grind
  | backward p => cases p <;> grind

omit [DecidableEq V] in
theorem AugmentPath.hasBottleneck_bottleneck : p.HasBottleneck (p.bottleneck hp) := by
  induction p with
  | nil => grind
  | forward p => cases p <;> grind
  | backward p => cases p <;> grind

end Network

open Network Cslib.Algorithms.Lean

section

variable {V : Type} [Fintype V] [DecidableEq V] [Hashable V] {N : Network V} {f : N.Flow}

inductive BFSParent (f : N.Flow) : V → Type where
| root : BFSParent f N.s
| forward {v} (u : V) (huv : f.flow u v < N.cap u v) (hu : f.dist u + 1 = f.dist v) : BFSParent f v
| backward {v} (u : V) (huv : 0 < f.flow v u) (hu : f.dist u + 1 = f.dist v) : BFSParent f v

def reconstruct (f : N.Flow) (m : Std.DHashMap V (BFSParent f)) (hm : ∀ x, x ∈ m ↔ f.dist x < ⊤)
    (v : V) (hv : v ∈ m) : TimeM {p : AugmentPath f v // p.IsShortest} := do
  ✓
  match m.get v hv with
  | .root =>
    return ⟨.nil, by simp [AugmentPath.IsShortest, AugmentPath.length]⟩
  | .forward u h hu =>
    have : f.dist u < f.dist v := by
      rw [← hu, ENat.lt_add_one_iff <| ne_top_of_lt <| le_self_add.trans_lt <|
        hu.trans_lt <| (hm v).1 hv]
    let ⟨p, hp⟩ ← reconstruct f m hm u (by
      rw [hm]; apply this.trans; rwa [← hm])
    return ⟨p.forward v h, by
      simpa [AugmentPath.isShortest_iff_dist_eq, AugmentPath.length, ← hu] using hp⟩
  | .backward u h hu =>
    have : f.dist u < f.dist v := by
      rw [← hu, ENat.lt_add_one_iff <| ne_top_of_lt <| le_self_add.trans_lt <|
        hu.trans_lt <| (hm v).1 hv]
    let ⟨p, hp⟩ ← reconstruct f m hm u (by
      rw [hm]; apply this.trans; rwa [← hm])
    return ⟨p.backward v h, by
      simpa [AugmentPath.isShortest_iff_dist_eq, AugmentPath.length, ← hu] using hp⟩
termination_by f.dist v

theorem time_reconstruct {f : N.Flow} {m hm v hv} :
    (reconstruct f m hm v hv).time ≤ f.dist v + 1 := by
  unfold reconstruct
  simp only [bind_pure_comp, TimeM.time_bind, TimeM.time_tick, Nat.cast_add, Nat.cast_one]
  rw [add_comm, ENat.add_le_add_iff_right (by simp)]
  cases m.get v hv with
  | root => simp
  | forward u h hu =>
    have : f.dist u < f.dist v := by
      rw [← hu, ENat.lt_add_one_iff <| ne_top_of_lt <| le_self_add.trans_lt <|
        hu.trans_lt <| (hm v).1 hv]
    simp only [TimeM.time_map, ← hu]
    exact time_reconstruct
  | backward u h hu =>
    have : f.dist u < f.dist v := by
      rw [← hu, ENat.lt_add_one_iff <| ne_top_of_lt <| le_self_add.trans_lt <|
        hu.trans_lt <| (hm v).1 hv]
    simp only [TimeM.time_map, ← hu]
    exact time_reconstruct
termination_by f.dist v

theorem time_reconstruct' {f : N.Flow} {m hm v hv} :
    (reconstruct f m hm v hv).time ≤ Fintype.card V := by
  rw [← Nat.lt_add_one_iff, ← ENat.coe_lt_coe, ENat.coe_add, ENat.coe_one]
  apply time_reconstruct.trans_lt
  rw [ENat.add_lt_add_iff_right (by simp)]
  apply f.dist_lt_card_of_lt_top
  rwa [← hm]

@[grind]
def BFSStepInvariant (f : N.Flow) (u : V) (l : List V) (m : Std.DHashMap V (BFSParent f)) (q : List V) (d : ℕ) :=
  l.Nodup ∧ q.Nodup ∧ l.Disjoint q
  ∧ f.dist u = d
  ∧ (∀ x, f.dist x ≤ d → x ∈ m)
  ∧ (∀ x, x ∈ q → x ∈ m ∧ (f.flow u x < N.cap u x ∨ 0 < f.flow x u))

@[grind]
def BFSStepProperty (f : N.Flow) (u : V) (l : List V) (m : Std.DHashMap V (BFSParent f)) (q : List V)
    (q' : List V) (m' : Std.DHashMap V (BFSParent f)) :=
  q'.Nodup
  ∧ (∀ x, x ∈ q' ↔ x ∈ q ∨ x ∈ l ∧ x ∉ m ∧ (f.flow u x < N.cap u x ∨ 0 < f.flow x u))
  ∧ ∀ x, x ∈ m' ↔ x ∈ m ∨ x ∈ q'

def bfsStep (f : N.Flow) (u : V) (l : List V) (m : Std.DHashMap V (BFSParent f)) (q : List V)
    (h : ∃ d, BFSStepInvariant f u l m q d) :
    TimeM {ret : List V × Std.DHashMap V (BFSParent f) // BFSStepProperty f u l m q ret.1 ret.2} := do
  ✓
  match l with
  | [] =>
    return ⟨(q, m), by
      rcases h with ⟨d, -, h₁, -, -, -, h₂⟩
      refine ⟨h₁, ?_, ?_⟩
      · simp
      · simp +contextual [h₂]⟩
  | v :: l =>
    if hv : v ∉ m then
      if hv' : f.flow u v < N.cap u v then
        let m' := m.insert v (.forward u hv' (by
          rcases h with ⟨d, -, -, -, hu, hm, -⟩
          apply (f.dist_le_dist_add_one_of_forward hv').antisymm'
          apply mt (hm _) at hv
          rwa [not_le, ← ENat.add_one_le_iff (by simp), ← hu] at hv))
        let ⟨(q', m''), h'⟩ ← bfsStep f u l m' (q ++ [v]) (by
          rcases h with ⟨d, h₁, h₂, h₃, h₄, h₅, h₆⟩
          rw [List.nodup_cons] at h₁
          rw [List.disjoint_cons_left] at h₃
          refine ⟨d, h₁.2, ?_, ?_, h₄, ?_, ?_⟩
          · simp [List.nodup_append', *]
          · simp [List.disjoint_append_right, *]
          · grind
          · grind)
        return ⟨(q', m''), ⟨h'.1, by grind⟩⟩
      else if hv' : 0 < f.flow v u then
        let m' := m.insert v (.backward u hv' (by
          rcases h with ⟨d, -, -, -, hu, hm, -⟩
          apply (f.dist_le_dist_add_one_of_backward hv').antisymm'
          apply mt (hm _) at hv
          rwa [not_le, ← ENat.add_one_le_iff (by simp), ← hu] at hv))
        let ⟨(q', m''), h'⟩ ← bfsStep f u l m' (q ++ [v]) (by
          rcases h with ⟨d, h₁, h₂, h₃, h₄, h₅, h₆⟩
          rw [List.nodup_cons] at h₁
          rw [List.disjoint_cons_left] at h₃
          refine ⟨d, h₁.2, ?_, ?_, h₄, ?_, ?_⟩
          · simp [List.nodup_append', *]
          · simp [List.disjoint_append_right, *]
          · grind
          · grind)
        return ⟨(q', m''), ⟨h'.1, by grind⟩⟩
      else
        let ⟨(q', m'), h'⟩ ← bfsStep f u l m q (by
          rcases h with ⟨d, h₁, h₂, h₃, _⟩
          rw [List.nodup_cons] at h₁
          rw [List.disjoint_cons_left] at h₃
          exists d
          grind)
        return ⟨(q', m'), by grind⟩
    else
      let ⟨(q', m'), h'⟩ ← bfsStep f u l m q (by
        rcases h with ⟨d, h₁, h₂, h₃, _⟩
        rw [List.nodup_cons] at h₁
        rw [List.disjoint_cons_left] at h₃
        exists d
        grind)
      return ⟨(q', m'), by grind⟩

theorem time_bfsStep {u l m q h} : (bfsStep f u l m q h).time = l.length + 1 := by
  rw [bfsStep]
  simp only [Prod.mk.eta, bind_pure_comp, dite_not, TimeM.time_bind, TimeM.time_tick]
  rw [add_comm, add_right_cancel_iff]
  split
  · simp
  · split_ifs <;> simp only [TimeM.time_map, List.length_cons] <;> exact time_bfsStep

def BFSInvariant (f : N.Flow) (q₁ q₂ : List V) (m : Std.DHashMap V (BFSParent f)) (d : ℕ) :=
  q₁.Nodup ∧ q₂.Nodup ∧ q₁.Disjoint q₂
  ∧ (∀ x ∈ q₁, f.dist x = d)
  ∧ (∀ x, x ∈ q₂ ↔ f.dist x = d + 1 ∧ ∃ y, f.dist y = d ∧ y ∉ q₁ ∧ (f.flow y x < N.cap y x ∨ 0 < f.flow x y))
  ∧ ∀ x, x ∈ m ↔ f.dist x ≤ d ∨ x ∈ q₂

theorem BFSInvariant.next_level {q m d} : BFSInvariant f [] q m d → BFSInvariant f q [] m (d + 1) := by
  rintro ⟨-, h₁, -, -, h₂, h₃⟩
  simp only [List.not_mem_nil, not_false_eq_true, true_and] at h₂
  have h₄ : ∀ x, x ∈ q ↔ f.dist x = d + 1 := fun x => ⟨fun hx => ((h₂ _).1 hx).1, fun hx => by
    simp only [h₂, hx, true_and]
    rcases f.exists_shortest_of_dist_lt_top x (by simp [hx]) with ⟨p, hp⟩
    rw [hp.dist_eq, ← ENat.coe_one, ← ENat.coe_add, ENat.coe_inj] at hx
    cases p with
    | nil => grind
    | @forward y p _ h =>
      refine ⟨y, ?_, Or.inl h⟩
      grind [hp.of_forward.dist_eq]
    | @backward y p _ h =>
      refine ⟨y, ?_, Or.inr h⟩
      grind [hp.of_backward.dist_eq]⟩
  refine ⟨h₁, .nil, List.disjoint_nil_right _, ?_, ?_, ?_⟩
  · simp +contextual [h₂]
  · simp +contextual [h₄]
  · simp [h₃, h₄, ← ENat.lt_add_one_iff, ← le_iff_lt_or_eq]

theorem BFSInvariant.property {m d} : BFSInvariant f [] [] m d → ∀ x, x ∈ m ↔ f.dist x < ⊤ := by
  rintro ⟨-, -, -, -, h₁, h₂⟩ x
  simp only [List.not_mem_nil, false_iff, not_and, or_false, not_false_iff, true_and] at h₁ h₂
  constructor
  · intro hx
    rw [h₂] at hx
    exact hx.trans_lt (ENat.coe_lt_top _)
  · intro hx
    rw [h₂]
    by_contra! hx'
    rcases f.exists_dist_le_of_dist_lt_top hx (d + 1)
      ((ENat.add_one_le_iff (by simp)).2 hx') with ⟨u, hu⟩
    apply h₁ _ hu
    rcases f.exists_shortest_of_dist_lt_top u (by simp [hu]) with ⟨p, hp⟩
    rw [hp.dist_eq, ← ENat.coe_one, ← ENat.coe_add, ENat.coe_inj] at hu
    cases p with
    | nil => simp [AugmentPath.length] at hu
    | @forward v p _ h =>
      refine ⟨v, ?_, Or.inl h⟩
      grind [hp.of_forward.dist_eq]
    | @backward v p _ h =>
      refine ⟨v, ?_, Or.inr h⟩
      grind [hp.of_backward.dist_eq]

end

variable {V : Type} [FinEnum V] [Hashable V] {N : Network V} {f : N.Flow}

def bfs (f : N.Flow) (q : List V) (m : Std.DHashMap V (BFSParent f))
    (h : ∃ d q₁ q₂, q = q₁ ++ q₂ ∧ BFSInvariant f q₁ q₂ m d) :
    TimeM {m : Std.DHashMap V (BFSParent f) // ∀ x, x ∈ m ↔ f.dist x < ⊤} := do
  ✓
  match q with
  | [] =>
    return ⟨m, by
      rcases h with ⟨d, _, _, h, h'⟩
      simp only [List.nil_eq, List.append_eq_nil_iff] at h
      rcases h with ⟨rfl, rfl⟩
      exact h'.property⟩
  | u :: q =>
    have h : ∃ d q₁ q₂, q = q₁ ++ q₂ ∧ BFSInvariant f (u :: q₁) q₂ m d := by
      rcases h with ⟨d, q₁, q₂, hq, h⟩
      rw [List.cons_eq_append_iff] at hq
      rcases hq with ⟨rfl, rfl⟩ | ⟨q₁, rfl, rfl⟩
      · exact ⟨_, _, _, by simp, h.next_level⟩
      · exact ⟨_, _, _, rfl, h⟩
    let ⟨(q', m'), h'⟩ ← bfsStep f u (FinEnum.toList V) m [] (by
      rcases h with ⟨d, q₁, q₂, rfl, -, -, -, h₁, -, h₂⟩
      exact ⟨d, by simp, .nil, by simp, h₁ u (by simp), by grind, by simp⟩)
    have : Finset.card {x | x ∉ m' ∨ x ∈ q ∨ x ∈ q'} < Finset.card {x | x ∉ m ∨ x = u ∨ x ∈ q} := by
      simp only at h'
      rcases h with ⟨d, q₁, q₂, rfl, h₁, h₂, h₃, h₄, -, h₅⟩
      rw [List.nodup_cons] at h₁
      rw [List.disjoint_cons_left] at h₃
      rcases h' with ⟨-, h₁', h₂'⟩
      simp only [List.not_mem_nil, FinEnum.mem_toList, true_and, false_or] at h₁'
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff]
      exists u
      grind
    bfs f (q ++ q') m' (by
      simp only at h'
      rcases h with ⟨d, q₁, q₂, rfl, h₁, h₂, h₃, h₄, h₅, h₆⟩
      rw [List.nodup_cons] at h₁
      rw [List.disjoint_cons_left] at h₃
      rcases h' with ⟨h₁', h₂', h₃'⟩
      simp only [List.not_mem_nil, FinEnum.mem_toList, true_and, false_or] at h₂'
      refine ⟨d, q₁, q₂ ++ q', by simp, h₁.2, h₂.append h₁' ?_, List.disjoint_append_right.2 ⟨h₃.2, ?_⟩, ?_, ?_, ?_⟩
      · grind [List.disjoint_left]
      · grind [List.disjoint_left]
      · grind
      · intro x
        rw [List.mem_append]
        constructor
        · rintro (hx | hx)
          · rw [h₅] at hx
            rcases hx with ⟨hx, y, hy, hy', hy''⟩
            exact ⟨hx, y, hy, by grind, hy''⟩
          · rw [h₂'] at hx
            rcases hx with ⟨hx, hx'⟩
            refine ⟨?_, u, by grind⟩
            rw [h₆, not_or, not_le, ← ENat.add_one_le_iff (by simp)] at hx
            apply hx.1.antisymm'
            rw [← h₄ u (by simp)]
            rcases hx' with hx' | hx'
            · exact f.dist_le_dist_add_one_of_forward hx'
            · exact f.dist_le_dist_add_one_of_backward hx'
        · intro ⟨hx, y, hy, hy', hy''⟩
          by_cases hy''' : y = u
          · subst hy'''
            by_cases hx' : x ∈ m
            · simp only [h₆, hx, ne_eq, ENat.coe_ne_top, not_false_eq_true, ENat.add_one_le_iff,
                lt_self_iff_false, false_or] at hx'
              exact Or.inl hx'
            · grind
          · grind
      · grind)
termination_by Finset.card {x | x ∉ m ∨ x ∈ q}

theorem time_bfs {q m h} :
    (bfs f q m h).time ≤ (Finset.card {x | x ∉ m ∨ x ∈ q} + 1) * (Fintype.card V + 2) := by
  induction hn : Finset.card {x | x ∉ m ∨ x ∈ q} using Nat.strong_induction_on generalizing q m with | _ n ih
  subst hn
  rw [bfs]
  simp only [TimeM.time_bind, TimeM.time_tick]
  split
  · simp only [TimeM.time_pure, add_zero, List.not_mem_nil, or_false]
    grind
  next u q h =>
    simp only [TimeM.time_bind, time_bfsStep]
    conv => lhs; arg 2; arg 1; simp only [FinEnum.toList, List.length_map, List.length_finRange, FinEnum.card_eq_fintypeCard]
    rw [add_left_comm, ← add_assoc, add_assoc _ 1 1, one_add_one_eq_two, add_comm, add_one_mul, add_le_add_iff_right]
    generalize hret : (bfsStep f _ _ _ _ _).ret = ret
    rcases ret with ⟨⟨q', m'⟩, h'⟩
    simp only at h' ⊢
    have h : ∃ d q₁ q₂, q = q₁ ++ q₂ ∧ BFSInvariant f (u :: q₁) q₂ m d := by
      rcases h with ⟨d, q₁, q₂, hq, h⟩
      rw [List.cons_eq_append_iff] at hq
      rcases hq with ⟨rfl, rfl⟩ | ⟨q₁, rfl, rfl⟩
      · exact ⟨_, _, _, by simp, h.next_level⟩
      · exact ⟨_, _, _, rfl, h⟩
    have : Finset.card {x | x ∉ m' ∨ x ∈ q ++ q'} < Finset.card {x | x ∉ m ∨ x ∈ u :: q} := by
      rcases h with ⟨d, q₁, q₂, rfl, h₁, h₂, h₃, h₄, -, h₅⟩
      rw [List.nodup_cons] at h₁
      rw [List.disjoint_cons_left] at h₃
      rcases h' with ⟨-, h₁', h₂'⟩
      simp only [List.not_mem_nil, FinEnum.mem_toList, true_and, false_or] at h₁'
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff]
      exists u
      grind
    grw [ih _ this rfl]
    gcongr
    rw [Nat.add_one_le_iff]
    exact this

theorem time_bfs' {q m h} :
    (bfs f q m h).time ≤ (Fintype.card V + 1) * (Fintype.card V + 2) := by
  grw [time_bfs, Finset.card_le_univ]

inductive FindShortestResult (f : N.Flow) : Type where
| found (p : AugmentPath f N.t) (hp : p.IsShortest)
| notfound (h : IsEmpty (AugmentPath f N.t))

def findShortest (f : N.Flow) : TimeM (FindShortestResult f) := do
  let ⟨m, hm⟩ ← bfs f [N.s] (.insert ∅ N.s .root)
    ⟨0, [N.s], [], rfl, by simp, by simpa [f.dist_eq_zero_iff] using fun _ => eq_comm⟩
  if ht : N.t ∈ m then
    let ⟨p, hp⟩ ← reconstruct f m hm N.t ht
    return .found p hp
  else
    return .notfound (by
      rw [hm, not_lt_top_iff] at ht
      simpa [← Flow.dist_eq_top_iff])

theorem time_findShortest : (findShortest f).time ≤ (Fintype.card V + 2) ^ 2 := by
  simp only [findShortest, bind_pure_comp, TimeM.time_bind]
  grw [time_bfs']
  split_ifs
  · simp only [TimeM.time_map]
    grw [time_reconstruct']
    grind
  · simp only [TimeM.time_pure, add_zero]
    grind

variable (N) in
def edmondsKarp : TimeM {f : N.Flow // f.IsMaximum} :=
  inner 0
where
  inner (f : N.Flow) : TimeM {f : N.Flow // f.IsMaximum} := do
    let res ← findShortest f
    match res with
    | .found p hp =>
      have hp' : 0 < p.length := by grind [AugmentPath, N.s_ne_t]
      ✓[p.length]
      let f' := f.apply p (p.bottleneck hp') hp.isSimple p.canAugment_bottleneck
      have : maxflow N - f'.value < maxflow N - f.value := by
        rw [tsub_lt_tsub_iff_left_of_le Flow.value_le_maxflow]
        simpa [f', f.value_apply] using p.bottleneck_pos
      inner f'
    | .notfound h =>
      return ⟨f, (maxflow_mincut_tfae.out 1 0).1 h⟩
  termination_by maxflow N - f.value

theorem edmondsKarp_inner_exists_edmondsKarpSeq (f : N.Flow) :
    ∃ n, ∃ (seq : EdmondsKarpSeq N n),
      seq.f 0 = f ∧ (edmondsKarp.inner N f).time ≤ (Fintype.card V + 3) ^ 2 * (n + 1) := by
  induction hn : maxflow N - f.value using Nat.strong_induction_on generalizing f with | _ n ih
  subst hn
  rw [edmondsKarp.inner]
  simp only [TimeM.time_bind]
  split
  next p hp _ =>
    generalize hf' : f.apply p (p.bottleneck _) _ _ = f'
    have hp' : 0 < p.length := by grind
    have : maxflow N - f'.value < maxflow N - f.value := by
      rw [tsub_lt_tsub_iff_left_of_le Flow.value_le_maxflow]
      simpa [← hf', f.value_apply] using p.bottleneck_pos
    rcases ih _ this (f := f') rfl with ⟨n, seq, hseq, hn⟩
    refine ⟨n + 1, {
      f := Fin.cases f seq.f
      p := Fin.cases p seq.p
      a := Fin.cases (p.bottleneck hp') seq.a
      a_pos := Fin.cases p.bottleneck_pos seq.a_pos
      isShortest := Fin.cases hp seq.isShortest
      canAugment := Fin.cases p.canAugment_bottleneck seq.canAugment
      hasBottleneck := Fin.cases p.hasBottleneck_bottleneck seq.hasBottleneck
      f_succ := Fin.cases ?_ seq.f_succ
    }, ?_, ?_⟩
    · simpa [hf'] using hseq
    · simp
    · simp only [TimeM.time_bind, TimeM.time_tick]
      grw [time_findShortest, hp.isSimple.length_lt_card, hn]
      grind
  next =>
    exact ⟨0, {
      f _ := f
      p := nofun
      a := nofun
      a_pos := by simp
      isShortest := by simp
      canAugment := by simp
      hasBottleneck := by simp
      f_succ := by simp
    }, by simp, by grind [time_findShortest]⟩

theorem time_edmondsKarp : (edmondsKarp N).time ≤ (Fintype.card V + 2) ^ 5 := by
  rw [edmondsKarp]
  rcases edmondsKarp_inner_exists_edmondsKarpSeq (0 : N.Flow) with ⟨n, seq, -, h⟩
  grw [h, seq.n_le_v_cubic]
  grind
