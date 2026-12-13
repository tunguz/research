import DoroIntegration

/-! Validate the signatures from a fresh import, including the exact two
upstream statement types used by the optional full build. -/

open Doro Doro.Imported

example : GlaubermanZStar := zStar
example : SimpleEvenOrder := evenOrder
example : SimpleInvolutionFusion := fusion
example : SplitD4Lang := splitD4Lang
example : SplitD4Structure := splitD4Structure
example : D4AutomorphismTables := splitD4Tables

example (i : TauCeti.ValidLieTypeIndex) : Entry i.Group := lie_entry i

section

variable (list : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
  ∃ i : TauCeti.CFSGIndex, Nonempty (G ≃* i.Group))
variable (sp : CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicOuterLeTwo)
include list sp

example : LiebeckRecognition := liebeck_of_catalogue list sp
example : HallLiebeckRecognition := hall_of_catalogue list sp
example : Q0 := q0_of_catalogue list sp
example : FiniteDoro := finiteDoro_of_catalogue list sp

end

#print axioms CFSG.ZStar.glauberman_zStar
#print axioms CFSG.FeitThompson.isSolvable_of_odd_natCard
#print axioms Doro.Imported.zStar
#print axioms Doro.Imported.evenOrder
#print axioms Doro.Imported.fusion
#print axioms Doro.Imported.moved_involution
#print axioms Doro.Imported.liebeck
#print axioms Doro.Imported.hall
#print axioms Doro.Imported.q0
#print axioms Doro.Imported.finiteDoro
#print axioms Doro.familyData_iff_entries
#print axioms Doro.familyEntry_cyclic
#print axioms Doro.familyEntry_of_outer_le_four
#print axioms Doro.familyEntry_alternating
#print axioms Doro.Imported.entry_of_squares
#print axioms Doro.Imported.entry_of_outPNice
#print axioms Doro.Imported.entry_of_inner_commutators
#print axioms Doro.Imported.Entry.projective
#print axioms Doro.Imported.statedEquiv
#print axioms Doro.Imported.typeD4Equiv
#print axioms Doro.Imported.familyEntry_typeD4
#print axioms Doro.Imported.pslTwo_involutions_conjugate
#print axioms Doro.Imported.typeAOne_involutions_conjugate
#print axioms Doro.Imported.linear_typeA_one
#print axioms Doro.exists_centralizer_square_det
#print axioms Doro.Imported.linear_commutator
#print axioms Doro.Imported.linear_squares
#print axioms Doro.Imported.typeAEquiv
#print axioms Doro.Imported.linear_typeA
#print axioms Doro.Imported.typeA_entry
#print axioms Doro.Imported.suzuki_involutions_conjugate
#print axioms Doro.Imported.suzuki_entry
#print axioms Doro.Imported.symplecticEquiv
#print axioms Doro.Imported.symplectic_outPNice_of_semilinear
#print axioms Doro.Imported.symplectic_outPNice
#print axioms Doro.Imported.symplectic_two_outPNice
#print axioms Doro.Imported.symplectic_typeC
#print axioms Doro.Imported.symplectic_typeB
#print axioms Doro.Imported.symplectic_typeB_two
#print axioms Doro.Imported.odd_typeB
#print axioms Doro.Imported.typeB_entry
#print axioms Doro.unitary_centralizer
#print axioms Doro.Imported.unitary_centralizer_det
#print axioms Doro.Imported.unitary_squares
#print axioms Doro.Imported.unitary_entry_all
#print axioms Doro.Imported.unitary_twistedA_all
#print axioms Doro.Imported.orthogonal_plus_entry
#print axioms Doro.Imported.orthogonal_minus_entry
#print axioms Doro.Imported.twisted_typeD
#print axioms Doro.Imported.split_typeD
#print axioms Doro.Imported.entry_of_outer_map
#print axioms Doro.Imported.entry_of_aut_kernel
#print axioms Doro.Imported.entry_of_two_classes
#print axioms Doro.Imported.adjointModel
#print axioms Doro.Imported.entry_E78
#print axioms Doro.Imported.entry_G2
#print axioms Doro.Imported.typeE7_entry
#print axioms Doro.Imported.typeE8_entry
#print axioms Doro.Imported.typeG2_entry
#print axioms CFSG.LieType.Chevalley.DoroF4.even_F4_exact_automorphism_normal_form
#print axioms Doro.Imported.typeF4_entry
#print axioms Doro.Imported.entry_of_diag_stable
#print axioms Doro.Imported.e6_even_diag_fusion
#print axioms Doro.Imported.e6_odd_diag_fusion
#print axioms Doro.Imported.twistedE6_even_diag_fusion
#print axioms Doro.Imported.twistedE6_odd_diag_fusion
#print axioms Doro.Imported.typeE6_entry
#print axioms Doro.Imported.twistedE6_entry
#print axioms Doro.Imported.triality_typeD4
#print axioms Doro.Imported.reeG2_entry
#print axioms Doro.Imported.reeF4_entry
#print axioms Doro.Imported.derived_equiv_of_normal
#print axioms Doro.Imported.ree_tits_equiv
#print axioms Doro.Imported.Tits.fixedToPerm
#print axioms Doro.Imported.Tits.titsD_involution_conj
#print axioms Doro.Imported.tits_entry
#print axioms Doro.Imported.sporadic_entry
#print axioms Doro.Imported.lie_entry
#print axioms Doro.Imported.entries
#print axioms Doro.D4.PairedToral.square_inner
#print axioms Doro.D4.PairedToral.norm_inner
#print axioms Doro.D4.PairedToral.square
#print axioms Doro.D4.PairedToral.fixed
#print axioms Doro.Imported.PinBlock.vec_generator
#print axioms Doro.Imported.descend_pinned
#print axioms Doro.Imported.pinned_equiv
#print axioms Doro.Imported.Split.arms_of_cartan
#print axioms Doro.Imported.Split.Pins.normal
#print axioms Doro.Imported.Split.Shape.inner
#print axioms Doro.Imported.Split.Represents.unique
#print axioms Doro.Imported.Split.parts
#print axioms Doro.Imported.Split.parts_graph
#print axioms Doro.Imported.Split.parts_field
#print axioms Doro.Imported.Split.parts_ker
#print axioms Doro.Imported.fieldSection_exists
#print axioms Doro.Imported.paired_rootDiag
#print axioms Doro.Imported.Split.outer
#print axioms Doro.Imported.Split.torus
#print axioms Doro.Imported.Split.inndiag_iff
#print axioms Doro.Imported.D4Lang.half_power
#print axioms Doro.Imported.D4Lang.reflectionMap_normalizes
#print axioms Doro.Imported.D4Lang.twist_square
#print axioms Doro.Imported.D4Lang.fixed_iff_point
#print axioms Doro.Imported.D4Lang.incl_centralizer
#print axioms Doro.Imported.langData_of_pins
#print axioms Doro.Imported.graphFieldClasses_of_pins
#print axioms Doro.Imported.splitD4Lang
#print axioms Doro.Imported.splitD4Structure
#print axioms Doro.Imported.splitD4Tables
#print axioms Doro.Imported.recognize
#print axioms Doro.Imported.liebeck_of_catalogue
#print axioms Doro.Imported.hall_of_catalogue
#print axioms Doro.Imported.q0_of_catalogue
#print axioms Doro.Imported.finiteDoro_of_catalogue
