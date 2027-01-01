module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.BookProblems.NyikosPerfectResolution

@[expose] public section

open Atlas461

/-- The ω-bounded part without a local compactness assumption. In particular
all the optimality properties survive this specialization, for the very
same continuous closed map with compact fibers. -/
theorem NyikosUse.bounded_resolution (X : Type) [TopologicalSpace X] [T2Space X]
    (hm : LocalMetric X) (hb : OmegaBound X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → X),
      T2Space Y ∧ LocallyCompactSpace Y ∧ LocalMetric Y ∧ ZeroDimensionalSpace Y ∧
      OmegaBound Y ∧ Cardinal.mk Y = Cardinal.mk X ∧
      (∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ → Weight X κ → Weight Y κ) ∧
      (∀ S : Set Y, IsClosed S → p '' S = Set.univ → S = Set.univ) ∧
      Function.Surjective p ∧ Continuous p ∧ IsClosedMap p ∧
      ∀ x : X, IsCompact (p ⁻¹' {x}) := by
  have : LocallyCompactSpace X := Atlas461.local_of_metric hm hb
  obtain ⟨Y,t,p,ht,hc,hl,hz,hs,hp,hmin,he,ho,hw⟩ :=
    Conjectures.BookProblems.NyikosPerfectResolution X hm
  exact ⟨Y,t,p,ht,hc,hl,hz,ho hb,he,hw,hmin,hs,
    isProperMap_iff_isClosedMap_and_compact_fibers.mp hp⟩

/-- At any infinite weight, the existence problem is unchanged by requiring
a clopen base. The forward direction uses a resolution of the given space. -/
theorem NyikosUse.weight_equivalence (κ : Cardinal.{0}) (hk : Cardinal.aleph0 ≤ κ) :
    (∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ LocalMetric X ∧
      OmegaBound X ∧ Weight X κ) ↔
    (∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ LocalMetric Y ∧
      OmegaBound Y ∧ Weight Y κ ∧ ZeroDimensionalSpace Y) := by
  constructor
  · rintro ⟨X, t, ht, hm, hb, hw⟩
    obtain ⟨Y, s, _, hty, _, hy, hz, hby, _, hwy, _⟩ :=
      NyikosUse.bounded_resolution X hm hb
    exact ⟨Y, s, hty, hy, hby, hwy κ hk hw, hz⟩
  · rintro ⟨Y, s, ht, hm, hb, hw, _⟩
    exact ⟨Y, s, ht, hm, hb, hw⟩
