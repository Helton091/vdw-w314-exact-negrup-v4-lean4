module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import W314Exact

@[expose] public section

/-!
# Proved Solution for `Green14.W_3_14 : Green14.W 3 14 = 186` (Standard Foundations Only)

Bridges the zero-Mathlib `[propext]`-only kernel proof `NegRupV4.X14 : NegRupV4.Exact 186 14`
directly into the verbatim `FormalConjectures/GreensOpenProblems/14.lean` target
`Green14.W_3_14 : Green14.W 3 14 = 186`, matching `Challenge.lean` character-for-character.
-/

section Definitions

variable {α : Type*} [AddCommMonoid α]

/-- `s` is the arithmetic progression of length `l` with first term `a` and difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`, for some first term and difference. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end Definitions

namespace Green14

open Set

/-- `N` is in this set if every 2-colouring of `{1, ..., N}` has a colour-`0` AP of length `k` or a
colour-`1` AP of length `r`. Matches `FormalConjectures/GreensOpenProblems/14.lean`. -/
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

/-- The least `N` in `mixedMonoAPGuaranteeSet k r`. -/
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

private lemma build_ap {N l a d : ℕ} {b : Fin 2} {coloring : Icc 1 N → Fin 2}
    (hd : 0 < d)
    (hl : ∀ i < l, a + 1 + i * d ≤ N ∧ ∀ hmem : a + 1 + i * d ∈ Icc 1 N, coloring ⟨a + 1 + i * d, hmem⟩ = b) :
    ∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l ∧ ∀ x ∈ s, coloring x = b := by
  let pt : Fin l → Icc 1 N := fun i =>
    ⟨a + 1 + i.val * d, ⟨by omega, (hl i.val i.isLt).1⟩⟩
  let val : Fin l → ℕ := fun i => a + 1 + i.val * d
  have hinj : Function.Injective val := by
    intro i j hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (by simpa [val] using hij))
  let s : Finset (Icc 1 N) := Finset.univ.image pt
  have hs_eq : ({(z : ℕ) | z ∈ s} : Set ℕ) = Set.range val := by
    ext z
    simp only [Set.mem_ofPred_eq, s, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨pt i, ⟨i, rfl⟩, rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [hs_eq]
    refine ⟨a + 1, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, hinj.encard_image]
      simp
    · ext z
      simp only [Set.mem_range, Set.mem_ofPred_eq, smul_eq_mul]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, by exact_mod_cast i.isLt, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by exact_mod_cast hi⟩, rfl⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (hl i.val i.isLt).2 ⟨by omega, (hl i.val i.isLt).1⟩

/-- Bridge from pure-`Init` unsatisfiability to membership in `Green14.mixedMonoAPGuaranteeSet 3 k`. -/
theorem mem_guaranteeSet_of_unsat {n k : ℕ}
    (hunsat : ∀ f : NegRupV4.Color, ¬ NegRupV4.Valid n k f) :
    n ∈ mixedMonoAPGuaranteeSet 3 k := by
  intro coloring
  let f : NegRupV4.Color := fun i =>
    if h : i + 1 ∈ Icc 1 n then decide (coloring ⟨i + 1, h⟩ = 0) else false
  have hnv : ¬ NegRupV4.Valid n k f := hunsat f
  by_contra hno
  apply hnv
  constructor
  · rintro a d hd hbound ⟨h0, h1, h2⟩
    apply hno
    left
    refine build_ap hd (l := 3) (a := a) (b := 0) fun i hi => ?_
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    · refine ⟨by omega, fun hmem => ?_⟩
      simp only [Nat.zero_mul, Nat.add_zero] at hmem ⊢
      have hv : f a = true := h0
      simp only [f, hmem, ↓reduceDIte, decide_eq_true_eq] at hv
      exact hv
    · refine ⟨by omega, fun hmem => ?_⟩
      have hmem' : a + d + 1 ∈ Icc 1 n := ⟨by omega, by omega⟩
      have hv : f (a + d) = true := h1
      simp only [f, hmem', ↓reduceDIte, decide_eq_true_eq] at hv
      have hsub : (⟨a + 1 + 1 * d, hmem⟩ : Icc 1 n) = ⟨a + d + 1, hmem'⟩ :=
        Subtype.ext (show a + 1 + 1 * d = a + d + 1 by omega)
      rw [hsub]
      exact hv
    · refine ⟨by omega, fun hmem => ?_⟩
      have hmem' : a + 2 * d + 1 ∈ Icc 1 n := ⟨by omega, by omega⟩
      have hv : f (a + 2 * d) = true := h2
      simp only [f, hmem', ↓reduceDIte, decide_eq_true_eq] at hv
      have hsub : (⟨a + 1 + 2 * d, hmem⟩ : Icc 1 n) = ⟨a + 2 * d + 1, hmem'⟩ :=
        Subtype.ext (show a + 1 + 2 * d = a + 2 * d + 1 by omega)
      rw [hsub]
      exact hv
  · intro a d hd hbound hall
    apply hno
    right
    refine build_ap hd (l := k) (a := a) (b := 1) fun i hi => ?_
    have hid : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    have hle : a + 1 + i * d ≤ n := by omega
    refine ⟨hle, fun hmem => ?_⟩
    have hmem' : a + i * d + 1 ∈ Icc 1 n := ⟨by omega, by omega⟩
    have hnf : ¬ (f (a + i * d) = true) := hall i hi
    simp only [f, hmem', ↓reduceDIte, decide_eq_true_eq] at hnf
    have hne : coloring ⟨a + i * d + 1, hmem'⟩ ≠ 0 := hnf
    have hval : coloring ⟨a + i * d + 1, hmem'⟩ = 1 := by
      have hlt := (coloring ⟨a + i * d + 1, hmem'⟩).isLt
      have hv0 : (coloring ⟨a + i * d + 1, hmem'⟩).val ≠ 0 := fun hz => hne (Fin.ext hz)
      exact Fin.ext (by omega)
    have hsub : (⟨a + 1 + i * d, hmem⟩ : Icc 1 n) = ⟨a + i * d + 1, hmem'⟩ :=
      Subtype.ext (show a + 1 + i * d = a + i * d + 1 by omega)
    rw [hsub]
    exact hval

private lemma extract_ap {M l : ℕ} (hl : 2 ≤ l) {s : Finset (Icc 1 M)}
    (hs : ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l) :
    ∃ a d : ℕ, 0 < d ∧ a + (l - 1) * d < M ∧
      ∀ i < l, ∃ z ∈ s, (z : ℕ) = a + 1 + i * d := by
  rcases hs with ⟨x, d, hcard, hset⟩
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hsub : ({(s' : ℕ) | s' ∈ s} : Set ℕ) ⊆ {x} := by
      rw [hset]
      rintro _ ⟨n, _, rfl⟩
      simp
    have hc1 : ENat.card ({(s' : ℕ) | s' ∈ s} : Set ℕ) ≤ 1 := by
      rw [ENat.card_coe_set_eq]
      exact le_trans (Set.encard_le_encard hsub) (by simp)
    rw [hcard] at hc1
    have : l ≤ 1 := by exact_mod_cast hc1
    omega
  have hmem_of : ∀ i < l, ∃ z ∈ s, (z : ℕ) = x + i * d := by
    intro i hi
    have h1 : x + i * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
      rw [hset]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
    simpa using h1
  obtain ⟨z0, _, hz0⟩ := hmem_of 0 (by omega)
  obtain ⟨z1, _, hz1⟩ := hmem_of (l - 1) (by omega)
  have hx1 : 1 ≤ x := by
    have := z0.property.1
    omega
  have hbound : (x - 1) + (l - 1) * d < M := by
    have := z1.property.2
    omega
  refine ⟨x - 1, d, hd_pos, hbound, fun i hi => ?_⟩
  obtain ⟨z, hzs, hz⟩ := hmem_of i hi
  exact ⟨z, hzs, by omega⟩

/-- Bridge from a valid 0-based colouring on `{0, ..., M-1}` to non-membership in `mixedMonoAPGuaranteeSet 3 k`. -/
theorem not_mem_guaranteeSet_of_valid {M k : ℕ} (hk : 2 ≤ k) {f : NegRupV4.Color}
    (hv : NegRupV4.Valid M k f) :
    M ∉ mixedMonoAPGuaranteeSet 3 k := by
  intro hmem
  let coloring : Icc 1 M → Fin 2 := fun x => if f (x.val - 1) then 0 else 1
  rcases hmem coloring with ⟨s, hs, h0⟩ | ⟨s, hs, h1⟩
  · obtain ⟨a, d, hd, hbound, hpts⟩ := extract_ap (by omega : 2 ≤ 3) hs
    have hred : ∀ i < 3, f (a + i * d) = true := by
      intro i hi
      obtain ⟨z, hzs, hz⟩ := hpts i hi
      have hcz := h0 z hzs
      dsimp only [coloring] at hcz
      have hsub : z.val - 1 = a + i * d := by omega
      rw [hsub] at hcz
      cases hf : f (a + i * d)
      · simp [hf] at hcz
      · rfl
    exact hv.1 a d hd hbound
      ⟨by simpa using hred 0 (by omega),
       by simpa using hred 1 (by omega),
       by simpa using hred 2 (by omega)⟩
  · obtain ⟨a, d, hd, hbound, hpts⟩ := extract_ap hk hs
    refine hv.2 a d hd hbound fun i hi => ?_
    obtain ⟨z, hzs, hz⟩ := hpts i hi
    have hcz := h1 z hzs
    dsimp only [coloring] at hcz
    have hsub : z.val - 1 = a + i * d := by omega
    rw [hsub] at hcz
    intro hf
    simp [hf] at hcz

private lemma guaranteeSet_mono {k r M₁ M₂ : ℕ} (hle : M₁ ≤ M₂)
    (h : M₁ ∈ mixedMonoAPGuaranteeSet k r) :
    M₂ ∈ mixedMonoAPGuaranteeSet k r := by
  intro coloring
  let res : Icc 1 M₁ → Fin 2 := fun x => coloring ⟨x.val, ⟨x.property.1, le_trans x.property.2 hle⟩⟩
  have lift (l : ℕ) (b : Fin 2)
      (hex : ∃ s : Finset (Icc 1 M₁), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l ∧ ∀ x ∈ s, res x = b) :
      ∃ s : Finset (Icc 1 M₂), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l ∧ ∀ x ∈ s, coloring x = b := by
    rcases hex with ⟨s, hs, hcol⟩
    let emb : Icc 1 M₁ → Icc 1 M₂ := fun x => ⟨x.val, ⟨x.property.1, le_trans x.property.2 hle⟩⟩
    refine ⟨s.image emb, ?_, ?_⟩
    · convert hs using 1
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_image, emb]
      constructor
      · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
        exact ⟨x, hxs, rfl⟩
      · rintro ⟨x, hxs, rfl⟩
        exact ⟨⟨x.val, ⟨x.property.1, le_trans x.property.2 hle⟩⟩, ⟨x, hxs, rfl⟩, rfl⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxs, rfl⟩
      exact hcol x hxs
  rcases h res with h0 | h1
  · exact Or.inl (lift k 0 h0)
  · exact Or.inr (lift r 1 h1)

/-- Bridge from pure-`Init` `NegRupV4.Exact n k` directly to `Green14.W 3 k = n`. -/
theorem W_eq_of_exact {n k : ℕ} (hk : 2 ≤ k) (h : NegRupV4.Exact n k) :
    W 3 k = n := by
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact h.1 (fun _ => false) ⟨fun _ _ _ hb => by omega, fun _ _ _ hb => by omega⟩
  have hupper : n ∈ mixedMonoAPGuaranteeSet 3 k := mem_guaranteeSet_of_unsat h.1
  obtain ⟨f, hv⟩ := h.2
  have hlower : n - 1 ∉ mixedMonoAPGuaranteeSet 3 k := not_mem_guaranteeSet_of_valid hk hv
  apply le_antisymm
  · exact Nat.sInf_le hupper
  · apply le_csInf ⟨n, hupper⟩
    intro N hN
    by_contra hlt
    have hle : N ≤ n - 1 := by omega
    exact hlower (guaranteeSet_mono hle hN)

/-- $W(3, 14) = 186$ from [AKS14], certified end-to-end by `NegRupV4.X14`. -/
theorem W_3_14 : W 3 14 = 186 :=
  W_eq_of_exact (by decide) NegRupV4.X14

/-- Upper bound `Green14.W 3 14 ≤ 186`. -/
theorem W_3_14_upper : W 3 14 ≤ 186 :=
  Nat.le_of_eq W_3_14

/-- Lower bound `Green14.W 3 14 ≥ 186`. -/
theorem W_3_14_lower : W 3 14 ≥ 186 :=
  Nat.le_of_eq W_3_14.symm

end Green14
