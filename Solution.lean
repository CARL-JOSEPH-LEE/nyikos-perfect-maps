module

public import Mathlib
public import Paper.Main
public import Paper.Statements

@[expose] public section

namespace Registry

open Set TopologicalSpace Cardinal

/-- Each point lies in an open metrizable subspace. -/
def LocalMetric (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ MetrizableSpace U

/-- Every countable subset has compact closure. -/
def OmegaBound (X : Type) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, s.Countable → IsCompact (closure s)

/-- The least cardinality of a topological basis. -/
def Weight (X : Type) [TopologicalSpace X] (κ : Cardinal.{0}) : Prop :=
  IsLeast {c | ∃ B : Set (Set X), IsTopologicalBasis B ∧ ((Cardinal.mk B)) = c} κ

/-- An irreducible zero-dimensional perfect resolution preserving cardinality and weight. -/
theorem resolution (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (hm : LocalMetric X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → X),
      T2Space Y ∧ LocallyCompactSpace Y ∧ LocalMetric Y ∧ ZeroDimensionalSpace Y ∧
      Function.Surjective p ∧ Continuous p ∧ IsClosedMap p ∧
      (∀ x : X, IsCompact (p ⁻¹' {x})) ∧
      (∀ S : Set Y, IsClosed S → p '' S = Set.univ → S = Set.univ) ∧
      mk Y = mk X ∧ (∀ κ : Cardinal.{0}, Weight X κ → Weight Y κ) ∧
      (OmegaBound X → OmegaBound Y) := NyikosPaper.main X hm

/-- In the ω-bounded case local compactness need not be assumed separately. -/
theorem bounded (X : Type) [TopologicalSpace X] [T2Space X]
    (hm : LocalMetric X) (hb : OmegaBound X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → X),
      T2Space Y ∧ LocallyCompactSpace Y ∧ LocalMetric Y ∧ ZeroDimensionalSpace Y ∧
      OmegaBound Y ∧ Cardinal.mk Y = Cardinal.mk X ∧
      (∀ κ : Cardinal.{0}, Weight X κ → Weight Y κ) ∧
      (∀ S : Set Y, IsClosed S → p '' S = Set.univ → S = Set.univ) ∧
      Function.Surjective p ∧ Continuous p ∧ IsClosedMap p ∧
      ∀ x : X, IsCompact (p ⁻¹' {x}) := NyikosUse.bounded_resolution_all_weights X hm hb

end Registry
