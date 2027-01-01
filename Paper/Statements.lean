module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Codes
public import Paper.Main

@[expose] public section

/-!
Statements in the variables of the paper. These lemmas leave the original
Goldbach files unchanged. The first two take the second projection as a
homeomorphism, so that both its inverse and its compact patches are explicit.
-/

open Set Topology TopologicalSpace Atlas461 NyikosForward461 NyikosPreimage

namespace NyikosCodes

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {A : Atlas X}

/-- Proposition 3.2, formula (3), for an arbitrary nonzero limit code. -/
theorem decode_limit (h : A.U = univ) (v : Space A.F) :
    (⋂ i : A.F, ⋂ (_ : v.val i = true), closure i.val) =
      {project A ((codeHomeomorph h).symm v)} := by
  let z := (codeHomeomorph h).symm v
  have he : code A z = v.val :=
    congrArg Subtype.val ((codeHomeomorph h).apply_symm_apply v)
  have hd := decode h z
  rw [he] at hd
  ext x
  simpa only [mem_iInter, mem_ofPred_eq] using Set.ext_iff.mp hd x

/-- Proposition 3.3. One positive coordinate gives a compact metrizable
clopen neighborhood of a whole compact set in the graph closure. -/
theorem compact_clopen_patch (h : A.U = univ) {K : Set (Resolution A)}
    (hk : IsCompact K) :
    ∃ i : A.F, let U := (codeHomeomorph h) ⁻¹' patch i
               K ⊆ U ∧ IsClopen U ∧ IsCompact U ∧ MetrizableSpace U := by
  obtain ⟨i, -, hi⟩ := positive h (hk.image (proper A).continuous) isOpen_univ (subset_univ _)
  have hc := (codeHomeomorph h).isCompact_preimage.mpr (patch_compact i)
  exact ⟨i, fun z hz => hi z (mem_image_of_mem _ hz),
    ⟨hc.isClosed, (patch_open i).preimage (codeHomeomorph h).continuous⟩,
    hc, compact_metrizable h hc⟩

/-- The zero vector occurs in the closure exactly when X is noncompact.
If it were absent, the entire compact set of limit codes would map onto X. -/
theorem zero_mem_iff (h : A.U = univ) :
    (fun _ : A.F => false) ∈ closure (range (evalF A.F)) ↔ ¬ CompactSpace X := by
  constructor
  · intro hz hc
    obtain ⟨P, hP, hsub, -⟩ := A.patch univ univ isCompact_univ
      (by rw [h]) isOpen_univ (subset_refl _)
    let i : A.F := ⟨P, hP⟩
    have hr : range (evalF A.F) ⊆ {v : A.F → Bool | v i = true} := by
      rintro _ ⟨x, rfl⟩
      exact (eval_true x i).mpr (hsub (mem_univ x))
    exact Bool.noConfusion (show false = true from
      closure_minimal hr (isClosed_eq (continuous_coord i) continuous_const) hz)
  · intro hnc
    by_contra hz
    have eq : carrier A.F = closure (range (evalF A.F)) := by
      ext v
      refine ⟨fun hv => hv.1, fun hv => ⟨hv, ?_⟩⟩
      by_contra hn
      have hzero : v = fun _ => false :=
        funext fun i => Bool.eq_false_iff.mpr fun hi => hn ⟨i, hi⟩
      exact hz (hzero ▸ hv)
    have hs : IsCompact (carrier A.F) := eq.symm ▸ isClosed_closure.isCompact
    have : CompactSpace (Space A.F) := isCompact_iff_compactSpace.mp hs
    have : CompactSpace (Resolution A) := (codeHomeomorph h).symm.compactSpace
    exact hnc ((onto A).compactSpace (proper A).continuous)

end NyikosCodes

/-- Corollary 6.1 with no local compactness assumption and no lower
bound on the weight. The same map satisfies all the conclusions. -/
theorem NyikosUse.bounded_resolution_all_weights (X : Type) [TopologicalSpace X] [T2Space X]
    (hm : LocalMetric X) (hb : OmegaBound X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → X),
      T2Space Y ∧ LocallyCompactSpace Y ∧ LocalMetric Y ∧ ZeroDimensionalSpace Y ∧
      OmegaBound Y ∧ Cardinal.mk Y = Cardinal.mk X ∧
      (∀ κ : Cardinal.{0}, Weight X κ → Weight Y κ) ∧
      (∀ S : Set Y, IsClosed S → p '' S = univ → S = univ) ∧
      Function.Surjective p ∧ Continuous p ∧ IsClosedMap p ∧
      ∀ x : X, IsCompact (p ⁻¹' {x}) := by
  have : LocallyCompactSpace X := local_of_metric hm hb
  obtain ⟨Y, t, p, ht, hc, hl, hz, hs, hp, hcl, hf, hi, he, hw, ho⟩ :=
    NyikosPaper.main X hm
  exact ⟨Y, t, p, ht, hc, hl, hz, ho hb, he, hw, hi, hs, hp, hcl, hf⟩
