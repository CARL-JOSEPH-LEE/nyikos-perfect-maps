module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.BookProblems.NyikosPerfectResolution

@[expose] public section

/-!
The graph closure is exactly the space of nonzero limiting codes.
This supplement uses the two public Goldbach modules without modifying them.
-/

open Set Topology Atlas461 NyikosForward461 NyikosPreimage

noncomputable section

namespace NyikosCodes

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
  [T2Space X] {A : Atlas X}

/-- A point in the graph closure always has at least one positive coordinate. -/
def encode (h : A.U = univ) (z : Resolution A) : Space A.F :=
  ⟨code A z, code_mem z, by
    obtain ⟨i, -, hi⟩ := positive h (isCompact_singleton (x := project A z))
      isOpen_univ (subset_univ _)
    exact ⟨i, hi z rfl⟩⟩

omit [T2Space X] in
theorem encode_continuous (h : A.U = univ) : Continuous (encode h) :=
  (continuous_code A).subtype_mk _

/-- Compact support over a positive coordinate turns the second projection
into a closed map. There is no compactness assumption on X itself. -/
theorem encode_closed (h : A.U = univ) : IsClosedMap (encode h) := by
  intro C hC
  refine isClosed_of_closure_subset ?_
  intro v hv
  obtain ⟨i, hi⟩ := v.property.2
  obtain ⟨D, hd, hsub, -⟩ := A.supp _ i.property
  have bound : patch i ∩ (encode h '' C) ⊆
      encode h '' (C ∩ project A ⁻¹' D) := by
    rintro _ ⟨hbit, z, hz, rfl⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    change project A z ∈ D
    by_contra hout
    have hz0 : code A z i = false := by
      refine forced hd.isClosed.isOpen_compl ?_ (show project A z ∈ Dᶜ from hout)
      intro x hx
      exact Bool.eq_false_iff.mpr fun he => hx (hsub ((eval_true x i).mp he))
    exact Bool.noConfusion (hz0.symm.trans (show code A z i = true from hbit))
  have hc := (((proper A).isCompact_preimage hd).inter_left hC).image (encode_continuous h)
  have hv' := (patch_open i).inter_closure (t := encode h '' C) ⟨hi, hv⟩
  exact image_mono inter_subset_left (closure_minimal bound hc.isClosed hv')

/-- The image is closed and contains the evaluation vectors, hence it is full. -/
theorem encode_bijective (h : A.U = univ) : Function.Bijective (encode h) := by
  refine ⟨fun z w he => code_injective h (congrArg Subtype.val he), ?_⟩
  intro v
  have hs : range (evalF A.F) ⊆ Subtype.val '' range (encode h) := by
    rintro _ ⟨x, rfl⟩
    let z : Resolution A := ⟨(x, evalF A.F x), subset_closure (mem_range_self x)⟩
    exact ⟨encode h z, mem_range_self z, rfl⟩
  have hc : v ∈ closure (range (encode h)) :=
    closure_subtype.mpr (closure_mono hs v.property.1)
  rw [(encode_closed h).isClosed_range.closure_eq] at hc
  exact hc

/-- The homeomorphism used in the paper is the second projection itself. -/
def codeHomeomorph (h : A.U = univ) : Resolution A ≃ₜ Space A.F :=
  (Equiv.ofBijective (encode h) (encode_bijective h)).toHomeomorphOfContinuousClosed
    (encode_continuous h) (encode_closed h)

theorem codeHomeomorph_apply (h : A.U = univ) (z : Resolution A) :
    (codeHomeomorph h z).val = code A z := rfl

/-- The closures of all sets whose bits are positive recover one point.
This is a description of the inverse map that uses only the code. -/
theorem decode (h : A.U = univ) (z : Resolution A) :
    {x : X | ∀ i : A.F, code A z i = true → x ∈ closure i.val} = {project A z} := by
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    obtain ⟨U, V, hu, hv, hz, hV, hd⟩ := t2_separation (Ne.symm hne)
    obtain ⟨i, hi, ht⟩ := positive h isCompact_singleton hu (singleton_subset_iff.mpr hz)
    obtain ⟨y, hy, hyi⟩ := mem_closure_iff.mp (hx i (ht z rfl)) V hv hV
    exact disjoint_left.mp hd (hi hyi) hy
  · rintro rfl i ht
    by_contra hnot
    have hf : code A z i = false := by
      refine forced isClosed_closure.isOpen_compl ?_ (show project A z ∈ (closure i.val)ᶜ from hnot)
      intro y hy
      exact Bool.eq_false_iff.mpr fun he => hy (subset_closure ((eval_true y i).mp he))
    exact Bool.noConfusion (hf.symm.trans ht)

end NyikosCodes
