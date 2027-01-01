module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.BookProblems.NyikosPerfectResolution

@[expose] public section

/-!
Theorem 1.1 as stated in the paper. The public theorem quantifies over
infinite weights. Here the weight clause also covers all finite weights,
and the conclusions describe a perfect map without using IsProperMap.
-/

open Set Cardinal Atlas461

namespace NyikosPaper

private theorem weight_ge_aleph0 {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : ℵ₀ ≤ mk X) {κ : Cardinal.{0}} (hw : Weight X κ) : ℵ₀ ≤ κ := by
  obtain ⟨B, hB, rfl⟩ := hw.1
  have hi : Function.Injective (fun x : X => {i : B | x ∈ i.val}) := by
    intro x y e
    by_contra hne
    obtain ⟨U, V, hu, _, hx, hy, hd⟩ := t2_separation hne
    obtain ⟨b, hb, hxb, hsub⟩ := hB.exists_subset_of_mem_open hx hu
    have h : (⟨b, hb⟩ : B) ∈ {i : B | x ∈ i.val} := hxb
    change {i : B | x ∈ i.val} = {i : B | y ∈ i.val} at e
    rw [e] at h
    exact disjoint_left.mp hd (hsub h) hy
  by_contra! small
  have : Finite B := lt_aleph0_iff_finite.mp small
  have : Finite X := Finite.of_injective _ hi
  exact hX.not_gt mk_lt_aleph0

/-- An irreducible perfect preimage with the same cardinality and weight,
including the case of finite weight. -/
theorem main (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (hm : LocalMetric X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → X),
      T2Space Y ∧ LocallyCompactSpace Y ∧ LocalMetric Y ∧ ZeroDimensionalSpace Y ∧
      Function.Surjective p ∧ Continuous p ∧ IsClosedMap p ∧
      (∀ x : X, IsCompact (p ⁻¹' {x})) ∧
      (∀ S : Set Y, IsClosed S → p '' S = Set.univ → S = Set.univ) ∧
      mk Y = mk X ∧ (∀ κ : Cardinal.{0}, Weight X κ → Weight Y κ) ∧
      (OmegaBound X → OmegaBound Y) := by
  rcases lt_or_ge (mk X) continuum with small | big
  · refine ⟨X, inferInstance, id, inferInstance, inferInstance, hm,
      PerfectSize.zeroDimensionalSpace_of_mk_lt_continuum small,
      Function.surjective_id, continuous_id, (fun s hs => by simpa using hs),
      fun _ => isCompact_singleton,
      ?_, rfl, fun _ => id, id⟩
    intro S _ e
    simpa using e
  obtain ⟨Y, t, p, ht, hc, hl, hz, hs, hp, hi, he, ho, hw⟩ :=
    Conjectures.BookProblems.NyikosPerfectResolution X hm
  obtain ⟨hcont, hclosed, hfib⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hp
  exact ⟨Y, t, p, ht, hc, hl, hz, hs, hcont, hclosed, hfib, hi, he,
    fun κ hx => hw κ (weight_ge_aleph0 (aleph0_le_continuum.trans big) hx) hx, ho⟩

end NyikosPaper
