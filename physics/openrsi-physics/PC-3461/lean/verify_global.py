"""Verify the global metric and isometry proofs in GLOBAL_VERIFICATION.md.

Run python3 -B lean/verify_global.py from PC-3461 with the pinned challenge
installed. Only compiler transcripts are shared. The generated Comparison
module and kernel exports stay in the private audit directory.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

from replay_export import replay
from verify import HERE, OFFICIAL, environment
from verify_positive import PERMITTED, checked


# Build in dependency order. Modules at the same level are independent.
LEVELS = (
    (
        "AdSAverage", "AdSImplicit", "AdSInverse", "AdSOrbit", "AdSPaths", "AdSPicard",
        "LensAxes", "LensHomogeneous", "LensInterval", "LineArc", "LineLift",
        "NegativeGronwall", "NegativeLens", "NegativeLipschitz", "NegativeMatching",
        "NonKerr", "PolarBasis", "PositiveReduction", "PositiveTwist", "SphereUnion",
    ),
    (
        "AdSChart", "AdSDisk", "AdSFlux", "AdSResponse", "AdSUniqueField", "LensBoost",
        "LensLabels", "LensRods", "LensTorus", "LineCut", "NegativeJunction", "NegativeTwist",
        "PolarRegular", "PolarSlope", "PositiveUnique", "SectionField",
    ),
    (
        "AdSGeometryFrame", "AdSUnique", "AdSVolterra", "LensLattice", "LensMaps",
        "LineBetween", "LineChart", "NegativeSystem", "PolarClosure", "SectionConnection",
        "SectionTrace",
    ),
    (
        "AdSEndpoint", "AdSGeometryBracket", "GlobalODE", "LensSingle", "LineWidth",
        "NegativeBound", "NegativeEstimates", "NegativeFlux", "NegativeJet",
        "NegativeNormalization", "NegativeReduction", "PolarEven", "SectionBasis",
        "SectionRicci",
    ),
    (
        "AdSFamily", "AdSGeometryPair", "GlobalPull", "LensClassification", "LineDiameter",
        "NegativeAffine", "NegativeMean", "NegativeReversal", "NegativeSection",
        "NegativeUniqueness", "PolarData", "SectionReduction",
    ),
    (
        "AdSGeometryLeaves", "AdSSection", "AdSUniform", "GlobalOverlap", "LineInterior",
        "NegativeClassification", "PolarVolume", "SectionTensor",
    ),
    ("AdSTwist", "AdSVelocity", "DistanceForm", "GlobalConstant", "LineResult", "PolarClock"),
    (
        "AdSBoost", "AdSNormal", "AdSThird", "AdSWeight", "DistanceConnection", "GlobalFrame",
        "PolarRate",
    ),
    ("AdSChange", "AdSJet", "AdSRiemann", "GlobalRadial", "PolarGauge"),
    ("AdSPull", "GlobalSlope", "PolarAxes"),
    ("AdSLocal", "GlobalProfiles", "PolarCartesian"),
    ("AdSResolution", "GlobalRigid", "PolarRays"),
    ("GlobalTwist", "MatchState", "PolarResult"),
    ("DiskInward", "GlobalAngular", "MatchResponse"),
    ("DiskGerm", "GlobalTurns", "MatchPath"),
    ("DiskRods", "GlobalQuotient", "MatchIntegral"),
    ("DiskForms", "GlobalLattice", "MatchODE"),
    ("DiskAnalytic", "GlobalAmbient", "MatchProfiles"),
    ("DiskPolar", "GlobalLinear", "MatchUnique"),
    ("DiskFilling", "GlobalLeaves", "MatchEnergy", "MatchJoin", "MatchStart"),
    ("GlobalSections", "MatchContinuation", "MatchGluing", "MatchInverse"),
    ("GlobalDevelop", "MatchOriginal", "MatchTest"),
    ("GlobalDescent", "MatchCover"),
    ("GlobalSphere", "MatchCountable"),
    ("GlobalPoint", "MatchLocalData", "SpherePatches"),
    ("DiskCoordinates", "GlobalProjection", "MatchLocalLength", "SphereHomeo"),
    ("DiskCharts", "GlobalCompletion", "MatchLocalSources", "SphereCover"),
    ("DiskAngles", "GlobalExchange", "MatchLocalLogs"),
    ("DiskLift", "GlobalClassification", "MatchLocalEstimate"),
    ("DiskMetric", "GlobalPolar", "MatchLocalGuard"),
    ("GlobalAtlas", "MatchLocalNecessary"),
    ("GlobalMetric", "MatchLocal"),
    ("GlobalSpace", "MatchTopology"),
    ("GlobalSmooth", "MatchMeasured"),
    ("GlobalResult", "MatchResult"),
    (
        "AtlasCover", "GlobalCommon", "GlobalGroup", "HopfBase", "LiftData", "NormSpace",
        "OrbitRods", "OrderJoint",
    ),
    (
        "ActionData", "ActionTorsion", "AtlasChange", "AtlasForms", "BaseMetric",
        "ConeConnected", "ConeForm", "HopfPolar", "NormCoordinates", "OrbitOrder",
        "OrderProfile",
    ),
    (
        "ActionGeneral", "ActionLine", "AtlasSmooth", "BaseHessian", "ConeEuclidean",
        "ConeOverlap", "HopfAction", "HopfLength", "NormGram", "OrbitSlice", "OrderFamily",
    ),
    (
        "ActionFrame", "AtlasInverse", "BasePolynomial", "ConeInverse", "HopfAxes",
        "HopfConjugate", "NormPull", "OrbitCover", "OrbitSphere", "OrderJet",
    ),
    (
        "ActionRotation", "AtlasSignature", "BaseRadial", "HopfLabels", "HopfMetric",
        "NormAxes", "OrbitPath", "OrbitResult", "OrderAxes", "SectionCoefficient",
    ),
    (
        "ActionNormal", "ActionOrientation", "AtlasRegular", "BaseTime", "ConeSection",
        "DistanceCov", "NormResult", "OrbitPrincipal", "OrderFlux", "SectionCoordinates",
    ),
    (
        "ActionFaithful", "BaseRigid", "ConePatch", "DistanceRicci", "LineQuotient",
        "OrbitPhysical", "OrderSimple", "SectionPullback",
    ),
    (
        "ActionOrbit", "ConeGluing", "DistanceSystem", "LineHausdorff", "NonhomLinear",
        "OrbitModel", "OrderScaled",
    ),
    (
        "ActionPhase", "ConeAmbient", "DistanceCoordinates", "LineCharacter", "LineLocal",
        "NonhomRegular", "OrbitBasis", "OrderCrossing", "SphereTurns",
    ),
    (
        "ActionAxis", "ConeResult", "DistancePull", "LineAxes", "NonhomResult", "OrbitFrame",
        "OrderCount",
    ),
    ("ActionBox", "HomLift", "LineEnds", "NonhomMap", "OrbitPull", "OrderMode", "SmoothLift"),
    (
        "ActionTube", "AtlasMetric", "HomSmooth", "LineOrbit", "NonhomConverse",
        "OrbitCoordinates", "OrderExchange",
    ),
    ("ActionPrincipal", "HomMetric", "OrbitOverlap", "OrderResult"),
    ("ActionSingular", "AtlasRestriction", "HomConverse", "OrderDifference", "OrderEndpointSigns"),
    ("ActionReflection", "AtlasResult", "FieldData", "OrderParity"),
    ("ActionRank", "OrbitResolution", "PairVolume", "RadialJet", "ThroatLocal"),
    ("ActionReturn", "KerrData", "PairTwist", "RadialConserve", "ThroatCandidate", "ThroatVarying"),
    ("ActionResult", "KerrPhysical", "KerrScalar", "PairScale", "ThroatAngles", "ThroatPatch"),
    ("KerrExtract", "KerrProfile", "LineAction", "PairLaplacian", "ThroatContinuation"),
    ("FieldShift", "KerrAngular", "KerrInverse", "PairExtend", "ThroatConstant"),
    ("FieldTangent", "KerrGram", "KerrSchild", "PairFields", "ThroatResult"),
    ("FieldSweep", "KerrOrbit", "KerrScaling", "PairDisk", "RadialSpin", "ThroatAtlas"),
    ("FieldOrthogonal", "KerrAxes", "PairRestrict", "RadialDisk"),
    ("FieldInverse", "KerrPeriods", "PairResult", "RadialRotate"),
    ("FieldAgreement", "KerrLimit", "PairAxes", "RadialBasis", "SphereAction"),
    ("KerrPullback", "KerrResult", "PairLocal", "RadialPolar", "SphereSlice", "WalkData"),
    (
        "GlobalWitness", "KerrLocal", "KerrSmooth", "NormalAtlas", "RicciCore",
        "SphereMotion", "WalkMatch", "WalkRegular",
    ),
    ("KerrMoments", "KerrRaw", "NormalRegion", "RicciData", "RicciTrace", "WalkArc", "WalkGlue"),
    (
        "KerrDisk", "NormalEnergy", "RicciCalculation", "RicciComponents", "RicciJets",
        "RicciRates", "RicciScalars", "WalkCover",
    ),
    (
        "KerrCartesian", "NormalLinear", "RicciContinuity", "RicciDerivatives",
        "RicciOnShell", "WalkPrincipal",
    ),
    ("KerrAtlas", "NormalResult", "RicciFlux", "RicciIdentify", "RicciPull", "WalkAxis"),
    ("KerrCompletion", "NormalMetric", "RicciPolar", "WalkTrack"),
    ("NormalPaths", "RicciAtlas", "WalkRead"),
    ("NormalPost", "RicciResult", "WalkEvaluate"),
    ("NormalIntegral", "RicciScale", "WalkPoles"),
    ("GaussianForm", "NormalStage", "RicciCovariance", "WalkProfile"),
    ("GaussianTime", "NormalSpray", "WalkBoundary"),
    ("GaussianHorizon", "NormalSolve"),
    ("GaussianStatic", "NormalExp"),
    ("GlobalResolution", "NormalChristoffel", "RicciWedge"),
    ("CatalogEndpoints", "DistanceResolution", "NormalVariation"),
    ("CatalogPoints", "IntrinsicChart", "NormalGauss"),
    ("IntrinsicReduce", "NormalFrame"),
    ("IntrinsicSweep", "NormalChange"),
    ("IntrinsicMetric", "NormalPullback"),
    ("IntrinsicCoordinates", "NormalBridge"),
    ("IntrinsicGram", "IntrinsicVacuum"),
    ("BridgeClock", "IntrinsicRegularity"),
    ("BridgeBasis", "IntrinsicPotential"),
    ("BridgeBuilt", "NullDiff"),
    ("BridgeSpacetime", "NullSpatial", "RimVolume"),
    ("BridgeAngular", "NullDifferentiate", "RimRadii"),
    ("BridgePull", "NullCurvature", "RimSpin"),
    ("BridgeLift", "NullTrace", "RimDisk"),
    ("BridgeDisk", "RimTube", "RimTurns"),
    ("OriginalMetric", "RimLift"),
    ("OriginalRank", "RimInterior"),
    ("OriginalSpatial", "RimResult"),
    ("OriginalSweep",),
    ("OriginalPull",),
    ("OriginalRegular",),
    ("OriginalSphere",),
    ("OriginalExtension",),
    ("OriginalPatch",),
    ("OriginalComposition",),
    ("OriginalInverse",),
    ("OriginalFamilies",),
    ("OriginalMaps",),
    ("OriginalExistence", "OriginalPartial", "SourcePairData"),
    ("CreatedDual", "OriginalLorentz", "OriginalPresent", "SourcePairPotential"),
    ("CreatedJet", "OriginalEinstein", "OriginalGerm", "SourcePairProduct"),
    (
        "CatalogRelation", "CreatedContraction", "NullFrame", "OriginalHorizon",
        "OriginalLocal", "SourcePairRestriction",
    ),
    ("CreatedNatural", "NullFirst", "OriginalKerr", "OriginalStationary", "SourcePairResult"),
    ("CatalogKerr", "CreatedScalar", "NullSecond", "OriginalNonstatic", "SourcePairSplit"),
    ("CreatedInvariant", "NullVectors", "SourcePairMaps"),
    ("NullConnection", "NullDual", "SourcePairIndividual"),
    ("CreatedBase", "NullMixed", "OriginalResolution"),
    ("CreatedCharts", "NullEquations"),
    ("CreatedAction", "CreatedFields", "CreatedPotential", "NullAmbient"),
    ("CreatedSmooth", "NullTest"),
    ("CreatedRotate", "NullTensor"),
    ("CreatedAtlas", "NullInduced"),
    ("CreatedPull",),
    ("CreatedResult",),
    ("CreatedEinstein",),
    ("CreatedPresentation",),
    ("CreatedClassification",),
    ("NullResult",),
    ("OriginalEquivalence",),
    ("CatalogInput",),
    ("CatalogConstruction",),
    ("CatalogQuotient",),
    ("CatalogFamily",),
    ("CatalogOrbits",),
    ("CatalogLabels",),
    ("CatalogResolution",),
    ("CatalogCharts",),
    ("CatalogOrbitSpace",),
    ("CatalogSheets",),
    ("CatalogComponents",),
    ("CatalogLabelTopology",),
    ("CatalogAttachment",),
    ("CatalogBranchCounts",),
    ("NegativeGeometry", "OrderCatalog"),
    ("OrderBranches", "OrderKerrGraph"),
    ("OrderDivision",),
    ("OrderNormalized",),
    ("OrderExtension",),
    ("OrderWeighted",),
    ("OrderLimit",),
    ("OrderLimitEnds",),
    ("OrderLimitSimple",),
    ("OrderLimitCrossing",),
    ("OrderResonance",),
    ("OrderAll",),
    ("SturmRolle",),
    ("SturmJacobi",),
    ("SturmSpectrum",),
    ("SturmRaising",),
    ("SturmHomogeneous",),
    ("BifurcationJets", "NegativeOrder"),
    ("BifurcationAxis", "BifurcationMismatch"),
    ("BifurcationHalf",),
    ("BifurcationSlice",),
    ("BifurcationDivide",),
    ("BifurcationMode",),
    ("BifurcationTest",),
    ("BifurcationChart",),
    ("BifurcationParameters",),
    ("BifurcationModel",),
    ("BifurcationWave",),
    ("BifurcationPair",),
    ("BifurcationRelative",),
    ("BifurcationMonotone",),
    ("BifurcationCrossing",),
    ("BifurcationFactor",),
    ("BifurcationRegular",),
    ("BifurcationResonance",),
    ("BifurcationSheet",),
    ("BifurcationCoordinates",),
    ("BifurcationLocal",),
    ("CatalogCollar", "SturmCompare"),
    ("SturmConjugate", "SturmMobius"),
    ("SturmTransport",),
    ("SturmPotential",),
    ("SturmOrdering",),
    ("SturmContinuation",),
    ("SturmConnected",),
    ("CatalogAdjacent", "SturmGround"),
    ("CatalogCurve", "SturmThreshold"),
    ("CatalogAttached", "SturmUpper"),
    ("CatalogCounts", "SturmLog"),
    ("CatalogResidual", "SturmFinite"),
    ("SturmEnergy",),
    ("SturmControl", "SturmParity"),
    ("SturmUniform",),
    ("SturmGap",),
    ("BifurcationResult",),
    ("BifurcationBounds",),
    ("BifurcationInterpolation",),
    ("BifurcationProfiles",),
    ("BifurcationObserve",),
    ("BifurcationTopology",),
    ("BifurcationPositions",),
    ("BifurcationFields",),
    ("BifurcationUniform",),
    ("SturmSpin",),
    ("SturmTransition",),
    ("SturmFiber",),
    ("BifurcationSliceK",),
    ("BifurcationFixed",),
    ("SturmLayer",),
    ("SturmTail",),
    ("OrderArea",),
    ("OrderRiccati", "OrderTest"),
    ("OrderPicone",),
    ("OrderCeiling",),
    ("OrderScale",),
    ("OrderMaximum",),
    ("NegativeBranches",),
)
AUDIT = {
    "Action": (
        "line_lift rod_coprime rod_of_flow volume_scale unit_transverse principal_tube "
        "principal general_local_slice near_stabilizer local_slice no_fixed"
    ),
    "Action.Aligned": "axis injective primitive_axis full_rank",
    "Action.Angular": "far",
    "Action.Axis": "acts tubular compare half",
    "Action.Frame": "bijective norm exists_frame rotate pinned phase_add",
    "Action.Geometry": (
        "isotropy faithful separate free_of_fixed has_velocity involutive "
        "singular_oriented"
    ),
    "Action.Local": "general",
    "Action.Normal": "dorbit R_add R_fix dejoint flow_continuous kernel sign_add",
    "Action.Orthogonal": "square reflected",
    "Action.RankTwo": "span sign torsion order_two reflect exceptional fold",
    "Action.Section": "continuous",
    "Action.Special": "axis",
    "Action.Transverse": "inverse box tube_chart",
    "Action.Tube": "quotient_open inj",
    "AdSAverage": "radial avg_zero bound delta cont real primitive diff",
    "AdSBoost": "smooth fixed differential localIso",
    "AdSChange": "natural",
    "AdSChart": "chart",
    "AdSDisk": "solve",
    "AdSEndpoint": "regular_sources uniform existence",
    "AdSGeometry": "of_dense pair recover",
    "AdSGeometry.LeafIso": (
        "bracket jac_deriv onto horizontal leaves area orientation warp angular_part"
    ),
    "AdSGeometry.Profile": "isometry",
    "AdSImplicit": "solve",
    "AdSInverse": "invert",
    "AdSJet": "first second natural",
    "AdSJet.Smooth": "first second symm",
    "AdSLocal": "pair",
    "AdSLocal.Patch": "curvature invariant",
    "AdSNormal": "nondegenerate sym_d sym_dd connection_n connection_l normal",
    "AdSOrbit": "realize",
    "AdSOrbit.Germ": "right unique",
    "AdSOrbit.RightGerm": "unique",
    "AdSPaths": (
        "flux sample_val avg_apply norm_avg avg_const avg_at_zero avg_zero near tracks "
        "scales primitive"
    ),
    "AdSPicard": "fixed",
    "AdSResolution": "axis shooting",
    "AdSResponse": "limit equation family inv_at analytic response uniform_eqns eventual_eqns",
    "AdSRiemann": "exists_curvature",
    "AdSSection": "origin invert speed actual",
    "AdSThird": "sym",
    "AdSTwist": "null_frame mixed pair",
    "AdSUniqueField": "unique",
    "AdSUniqueField.Flow": "limit",
    "AdSVolterra": "local_bounds family",
    "AdSVolterra.Local": "bounds",
    "AdSWeight": "preserves",
    "Atlas": (
        "through chart surj interior make dreg ang_smooth wrap_smooth wrap_near dreg_bij "
        "frequent extend consistent transfer wrap_pull lift restrict overlap_iff "
        "varying_maps homogeneous_maps classification fromModels regular_signature "
        "axis_signature"
    ),
    "Atlas.Filling": "center regular signature smooth",
    "Atlas.Preserves": "lift_regular symm bij",
    "Atlas.Represents": "smooth regular",
    "Base": "induced actual scaling radial differential rigid affine",
    "Base.Local": "dR eikonal hessian constraint polynomial alternative",
    "Bifurcation": (
        "axis_p axis_a axis_b choose_section chart kerr_coords crossing normalized "
        "bend_axis bend_half mode_half transversality jointG jointP jointQ fixed_arc "
        "every_large_order infinite_orders raw_axis raw_inside jet_flow balance_flow "
        "classification every_order exact_test clear_near pairs bend_d balance "
        "affine_system model_start model_finish compare_d compare_positive wr_same "
        "compare_rate spin_eq param_gap represents_model profile_cont derivative_cont "
        "thresholds curves affine_closure bifurcation spinAt_ne exact_match analytic_test "
        "clear_open profile_embedding convergence uniform_jets uniform_closure "
        "convergence_model wave_balance current_d wave_start nested tilts_connected "
        "connected compact_tilts attached_swap fiber_peak fiber_pair fiber_range "
        "fiber_count cut_upper separation uniform_gap spin_unique layer_analytic "
        "central_det symmetrize peak_mono spinAt_d graph_vanish tau_strict tau_limit "
        "tilts_iff cut_mono edge_limit levels spinAt_anti unique_tilt uniform_control "
        "plus_control cut_lower threshold_estimate cut_limit"
    ),
    "Bifurcation.Arc": "both",
    "Bifurcation.AxisBounds": "third_bound universal approximate slope_error observed_warp",
    "Bifurcation.Branch": "fixed_spin",
    "Bifurcation.Choice": "square_lt bij potential",
    "Bifurcation.Control": "decay",
    "Bifurcation.Dirichlet": "compare size_pos parity transport",
    "Bifurcation.Equation": "monotone many oscillate",
    "Bifurcation.Extends": "partial₁",
    "Bifurcation.Joint": "map_cont",
    "Bifurcation.Positions": "p_family q_family",
    "Bifurcation.Ready": "raw",
    "Bifurcation.Region": (
        "analytic_coords inverse decode_factor shot kerr normalized regular compare_ext "
        "resonance unique sheet exact_resonance spin_d"
    ),
    "Bifurcation.Regular": "dirichlet",
    "Bifurcation.Resonance": "analytic sharp strict single ordered bound upper",
    "Bifurcation.Sheet": "closure",
    "Bifurcation.affine": "near zero",
    "Bridge": (
        "turns_eq vector_angle original_angle fix_gauge construct on_time clock path_cont "
        "translate shifted"
    ),
    "Bridge.Built": (
        "localAngle_eq normalized at_time carried lattice topology disk_pull "
        "representative open_chart pull valid radius_pos radius_cont scalar radius_eq "
        "roll_smooth disk_lift section_smooth regular_lift axis_lift transport sphere"
    ),
    "Bridge.Rim": (
        "smooth_shrink smooth_remain shape rotate_formula turns_flip tube adjust_eq "
        "rotate_smooth weight_even weight_zero volume even_disk"
    ),
    "Catalog": (
        "curve_connected collar side_closure nearby_side collar_unique attached_ordinary "
        "attached_flip attached_symmetric attached_local attached_lifts signed_pair "
        "branch_range local_component total_component labelled_meets attachment other_set "
        "detached_iff exhaust branch_eq paired stable shooting coordinates continuous_flip "
        "closed_kerr open_nonKerr closed_symmetric chart half_convex half_closure plot_val "
        "plot_eq in_side plot_near plot_inverse through image_component same_component "
        "meets build_code onto_entries forget_label onto_points eq_K eq_locus eq_order "
        "ordered_count patch_count lifts_in even_global both_global odd_disjoint "
        "global_count attached_counts nearby_attachment entire_curve all_attachments "
        "adjacent_exists adjacent_iff residual_closed ends admissible models end_unique "
        "direct reverse construction excludes family polynomial reflected "
        "continuous_exchange local_topology global_topology labels member_label in_sector "
        "equality asymmetric symmetric fixed_iff fibers collapsed saturation open_orbit "
        "proper_orbit orbit_closure separated regular_orbits count tag_eq point_last "
        "correspond horizonClasses spacetimeClasses localClasses representatives "
        "exchange_twice direct_point reverse_point profile matched no_residual_near "
        "residual_avoids signed_criterion in_component_closure joined fundamental "
        "same_local global kerr_iff classification separated_image one_sheet read_code "
        "realize describe homogeneous_order unique_limit_order closure_component_order "
        "order_closure order_closure_local order_closure_total attachment_order parity "
        "component_odd symmetric_odd even_labels odd_side_local odd_side_total "
        "order_component order_local order_total side_component"
    ),
    "Catalog.Input": "pair_iff metric_iff section_iff any_iff patch_iff kerr five",
    "Catalog.Label": "twice",
    "Catalog.Point": "invariant gives opposite other_eq twice bounds",
    "Cone": (
        "along_base ambientPatch extend inherit transfer avoids second_zero linearization "
        "conjugation unique glue transport patch determine normal_pos normal labels "
        "constant_pair both necessity norm_sum contact_sum coordinate converse iff_normal "
        "deck_unitary representative recover smooth_rep action_val action_cont "
        "action_bijective connected conjugate deck_labels"
    ),
    "Cone.Coordinate": "inverse open_nhds compare",
    "Cone.Unitary": "complex compose",
    "Created": (
        "atlas chart_smooth continuous homeo exists_center einstein polar positive "
        "covector formula of_atlas of_reduction represents pulled compare carries smooth_g "
        "smooth_h smooth_F five vacuum classification comparison"
    ),
    "Created.Center": "moves smooth_above invariant",
    "Created.Presentation": (
        "spatial_isometry horizon_maps horizon_classification maps classification"
    ),
    "Disk": (
        "point_embed axes radial_rate angular_rate inverse smooth_build smooth_unpack "
        "changes transverse_sq recover filling good primitive extension start inward "
        "represented velocity square horizontal_pair match_lift gram block_polar "
        "match_point scale_sq twisting"
    ),
    "Disk.Extension": "punctured",
    "Disk.Form.Good": "pair full positive",
    "Distance": (
        "smooth_volume smooth_distance coordinates reverse derivative pull pull_inv "
        "chart_forward chart_inverse input_pull realization chart"
    ),
    "Distance.Equation": "choose",
    "Distance.Link": (
        "christoffel trace_none radial_rate metric_law inverse_law one_law cov_law "
        "coefficient_law density_trace gram_rate inside sq_density inv dgram ddensity "
        "mixed radial_ricci angular_ricci ric_law iff_horizon"
    ),
    "Field": (
        "straight_coordinates agreement V_zero inverse_mapping rel_near coordinates "
        "perpendicular split onto parallel recenter tangential relates smooth_sweep "
        "sweep_angle sweep_line derivative smooth_V rank regular energy_bound linear_ray "
        "round_scale round_small conserve polar normal_D velocity_axis"
    ),
    "Field.Atlas": "center smooth_move orthogonal dot_D region restrict data",
    "Field.Atlas.Region": "speed bound norm radial_D linear radial normal",
    "Field.Data": (
        "smooth_G smooth_B radial_dot unit_speed gauss_D killing angular_D field_D "
        "move_mixed"
    ),
    "Field.MetricAtlas": "normalize",
    "Field.MetricAtlas.Coordinates": (
        "invariant atlas preserves smooth_G smooth_B smooth_shift shift_D"
    ),
    "Field.MetricAtlas.Rechart": "here regular",
    "Field.Rel": "symm at_point smooth metric covector injective natural gram form",
    "Field.Spin": (
        "det_one basis_eq angular link_metric link_form push_nonzero metric_smooth "
        "form_smooth regular_near transform half_turn quarter_turn primitive_rate"
    ),
    "Gaussian": (
        "coefficients norm normal_form normal killing_deriv double_zero degenerate "
        "frobenius nonstatic diffeomorphism flow_chart killing"
    ),
    "Geodesic": (
        "force_scale frame rescale_le prim_D J_D J_scale uniform applyPathL_eq paths_open "
        "local_estimate post_D post_smooth post_smoothAt smooth_inverse straight scale_le "
        "speed_scale position_scale position_D speed_D coef_D"
    ),
    "Geodesic.Change": "inverse_D injective",
    "Geodesic.LocalMetric": "change invertible force_smooth formula",
    "Geodesic.Spray": "equation_scale solve linearization smooth_equation equation_D",
    "Geodesic.Spray.Family": (
        "derivative_exp velocity acceleration diagonal variation_speed gauss variation "
        "speed_D_zero"
    ),
    "Global": (
        "common_connected band_connected globalLabels angularDifferential rodHomeo "
        "localChart lift rods_change reverse_full sufficient classification common_open "
        "filled ambient necessary wholeLeaves homogeneous descent lift_regular converse "
        "form_split spacetime canonical exchange_point exchange_respects exchangeSpace "
        "identity periods period_labels labels push_left push_embed transition translation "
        "trajectory continuation normalize rigidity point_radians point_cont point_surj "
        "orbit_point bearings_right polar phase_pack pack_phase projection_pack projects "
        "remove_scale pull_flow agreement dense quotientClassification fromModels rigid "
        "sections tensor_smooth full_model realize evaluate modelSpace model_reg covering "
        "orbit_eq radius_cont shift_inj SmoothLift exchange_smooth action_smooth"
    ),
    "Global.Angular": "near vertical overlap shiftEq",
    "Global.Lifts": "uniform",
    "Global.LocalLifts": "uniform action",
    "Global.Overlap": "radius regular symm preserves smoothLift",
    "Global.PatchIso": "angular leaf unitScale",
    "Global.Preserves": "overlap",
    "Global.Projects": "period",
    "Global.Rel": "log scaled extent component radial areaEq",
    "Global.Scaled": "shear nonconstant constantWarp compare volume slopeConst affine",
    "Global.Twisted": "regular rods omega matching",
    "Global.Uniform": "formula onto",
    "Hom": "formula quadratic polarize",
    "Hopf": (
        "affine rod_scale hopf_angles unit orthogonal length radial metric generator "
        "injective transport smooth differential speed_norm speed_contact"
    ),
    "Intrinsic": (
        "scalar_smooth scalar_invariant scalar_formula vacuum_iff diff_local coordinates "
        "invertible change_metric change_form metric form inv_smooth d_param lin_bij "
        "projection smooth derivative velocity angular radial bijective reduce produce"
    ),
    "Intrinsic.Components": "smooth_coefficient coefficient_congr",
    "Intrinsic.HorizonEquation": "vacuum potential",
    "Intrinsic.Match": "inv symbol ricci cov coefficient horizon",
    "Intrinsic.Scalar": "components change reciprocal dh law same_chart",
    "Intrinsic.Vacuum": "invariant chart_smooth continuous",
    "Kerr": (
        "completion radial extract inverse comparison local_profiles local_necessary "
        "local_iff horizon_iff block_eq regular_eq physical_iff realize invertible smooth "
        "differential turns pullback_eq pullback affine_frame raw non_kerr necessary "
        "isometric compact_leaf exclude analytic"
    ),
    "Kerr.Horizon": (
        "jac reduced He Hee Hes basis polar_derivative axisL axisR physical factor "
        "radial_eq volume Hss angular model at_zero limit metric normalized_limit dshear "
        "regular vacuum rotation frame periods primitive warp curvature radial norm signed "
        "system profiles match_iff angular_change cancel corrected_cont polar_eq generator "
        "χ_horizon F_horizon"
    ),
    "Kerr.Range": "pk first second system",
    "Kerr.Signs": "expression nonzero at_zero sBlock analytic moment speed",
    "Kerr.Smooth": "regular agree",
    "Lens": "single_labels reversed_labels independent twisting_iff single_iff",
    "LensAxes": "unique",
    "LensAxes.Match": "transport",
    "LensBoost": "null_rotation kernel vertical_iff",
    "LensHomogeneous": "necessary conjugate_iff",
    "LensInterval": "rigidity interval warp affine_warp",
    "LensLabels": (
        "reflect_map both_signs coordinates bijective action_map determined signed_iff "
        "classification"
    ),
    "LensLattice": (
        "classify_discrete surjective periods_iff primitive_preimage recover primitive_iff "
        "index lattice_formula map_lattice admissible identity_iff classify flip_map "
        "flip_iff finite_phases finite_index periods_discrete lattice_discrete"
    ),
    "LensMaps": "of_single reversed single",
    "LensRods": "of_profile twisting single",
    "LensSingle": (
        "mirror_involutive linear_apply phase_involutive reduce_mirror deck_map deck_iff "
        "lattice_map lattice_iff swapped_iff conjugate_mem conjugate_involutive "
        "conjugate_rotate orbit_iff"
    ),
    "LensTorus": (
        "rotate_zero rotate_add rotate_mem free_iff torsion_injective in_torsion order "
        "deck_free identity_iff classify cyclic flip_map flip_iff reflect_mem "
        "reflect_involutive reflect_rotate"
    ),
    "Line": (
        "model closed_action everywhere kills_exception same_kill one_character axis "
        "no_winding globally_nontrivial unit_strict inverse_cont primitive orbit_open "
        "hausdorff same_axis middle end_open descends present transversal_data quotient "
        "fundamental diagram universal box_lift shrink classify incompatible span interval"
    ),
    "Line.Arc": "flip join",
    "Line.At": "of_box",
    "Line.Boxes": "width arcs",
    "Line.Cut": "between add",
    "Line.Patch": "cut separates circle",
    "Line.Width": "pos on_arc endpoint diameter",
    "Match": (
        "analytic_shot can_open scalar_test cover scalar_iff joined glue inverse "
        "local_test measurements step solution_analytic both equations neighborhood "
        "classification init_flow start analytic_vector flow_unique local_solution "
        "locally_closed local_extension exchangeHomeo"
    ),
    "Match.Flow": "splice",
    "Match.Launch": "reach energy extend_shot at_axis profile unique shot",
    "Match.Local": "near small_near guard_near incoming necessary refined",
    "Match.Local.Short": "estimate length_area weakU weakD deltaG deltaP weighted",
    "Match.Local.Tail": "slope_bound dD",
    "Match.Reader": "recorded rational domain_open residual_analytic output_analytic accept",
    "Match.Response": "germ scale rhs_eval response",
    "Negative": (
        "affine_iff off_locus classification parameters range normalized_iff unique_gram "
        "non_affine opposite_iff necessary realize unique"
    ),
    "Negative.Opposite": "symm",
    "Negative.Represents": "reduced",
    "Negative.System": "congr base_pos interior",
    "NegativeAffine": "affine_iff",
    "NegativeBound": "warp_lt sharp",
    "NegativeEstimates": "slope_bound delta",
    "NegativeFlux": "bound delta",
    "NegativeGronwall": "lower vanish",
    "NegativeJet": "first second_zero_iff second",
    "NegativeJunction": "glue",
    "NegativeLens": "cyclic projections order identity_iff classify flip_map flip_iff",
    "NegativeLipschitz": "bound",
    "NegativeMatching": (
        "opposite_iff scaled_energy shell_of_flow rescale reciprocal_chart crossing"
    ),
    "NegativeMean": "saturation averages strict bound",
    "NegativeNormalization": "scale normalize normalize_iff reparametrize rebase unitSlope",
    "NegativeReversal": "reflect reflect_iff",
    "NegativeSection": "crossing near_axis",
    "NegativeTwist": "current_deriv nonzero",
    "Nodal": (
        "bend far_bend locations stable crossing retract_at divide zero_jet start_defect "
        "reflected_jet finish_defect swap_invariant extends_curvature curvature_live "
        "family balance axes jet_family jet_eq jet_d jet_smooth propagation kerr_values "
        "kerr_data kerr_open limit_balance limit_sturm initial ratio_pair limit_ends Sturm "
        "count divide_second crossing_parity parity from_right ends continuous_extent "
        "index_near index_reverse limit_obstruction local_order order_classification "
        "value_cont nonzero_derivative value_analytic no_double simple extends_weighted "
        "smooth_weighted weighted_live"
    ),
    "Nodal.Barrier": (
        "primitive_mono parabolic nodal nonlinear_bound explicit lower_range upper_range "
        "envelope top_limit comparison_scale level_scale ceiling_scale test"
    ),
    "Nodal.Barrier.Mode": "at_zero increase riccati strict",
    "Nodal.Difference": "factor",
    "Nodal.Extends": "next limit interior",
    "Nodal.Oscillation": "crossing branch simple locations",
    "NonKerr": (
        "diagnostic_formula affine_diagnostic local_obstruction null_rotation_forces_zero "
        "obstructed_solution"
    ),
    "Nonhom": (
        "converse iff_normal linear_turn derivative patch linear_bij vert isometric "
        "chartIso regular labels value whole normal"
    ),
    "Norm": "normalize exists_frame",
    "Norm.Frame": (
        "no_cone axis_iff regular_rod primitive homeo derivative maps turns determinant "
        "gram pullback pullback_form period_map period_neg period_iff model twisted full"
    ),
    "Null": (
        "coordinates polar_sym polar_smooth diff_congr diff_d diff_mul diff_sum "
        "diff_second commute arg_z ext lower polar compare entries sweep_D potential "
        "equation"
    ),
    "Null.Entries": "eq",
    "Null.Frame": (
        "comm ctt cmm ctm ctz cmz czz eval_dual pair contract equation coefficient induced "
        "space ti mi itm ttmm mttm ztt ztz sym dT dM mmtt zmtz spatial2 eq raise_z hz hh "
        "gamma"
    ),
    "Null.Neighborhood": "sym time m mtz mtt mzz zzz",
    "Null.Regular": (
        "inv_sym inverse spatialR_eq trace_R dlow_eq lower_diff upper_eq dg_sym dd_sym "
        "dd_comm nearby smooth_Γ Γ_sym compatible trace_ricci"
    ),
    "Null.Test": "spatial extended rank near",
    "Null.Vacuum5": "field regular evaluated_smooth pulls restrict vacuum",
    "Orbit": (
        "mix_surj mix_reduce lattice_eq transfer resolve no_circle area independent "
        "signed_data signed framed radial quotient geometric card label normalized glued "
        "physical undo_pull raw_pull normal_pull classification equivariant classify free "
        "onto torsion_iff collapse_iff fibers"
    ),
    "Orbit.Adapted": "repack",
    "Orbit.Diagram": "retract independent",
    "Orbit.Interval": "extend transversal",
    "Orbit.LocalData": "free diagram",
    "Orbit.Pull": "trans",
    "Orbit.Resolution": (
        "original normalized forward backward overlap_iff coefficient atlas_iff "
        "classification"
    ),
    "Orbit.Slice": "stabilizer same",
    "Original": (
        "inverse_smooth five_iff five_exists solution created reduce realization "
        "charts_cover disks_cover nonsingular original_iff atlas_iff partial_iff "
        "local_label germ component lorentz_scale ext chart cover field_cont lift_on lift "
        "same single_cover present rank change free frequent regular intrinsic criterion "
        "recenter spatial centered lift_sphere smooth_radius stationary_reg disk_wedge "
        "vectors restrict_product horizon_iff canonical_pair separated change_base "
        "separate_pair"
    ),
    "Original.Carries": "trans symm partial_map",
    "Original.CarriesOn": "trans",
    "Original.HorizonIso": "rank carries product_isometry",
    "Original.Lift": "trans",
    "Original.Reduction": (
        "pull einstein five square kill zero_derivative horizon kerr_necessary kerr_global "
        "kerr_local through source profiles local_classification section_classification "
        "disk_lift signature smooth complete forward backward maps classification "
        "nonstatic_at nonstatic individual factor horizon_maps horizon_classification "
        "horizon_iff_spacetime"
    ),
    "Original.Represents": "smooth pull stationary",
    "Original.Spatial": "metric form gaussian diff deriv onto represents",
    "Pair": (
        "smooth axis positive_metric warp_pos enter_pull leave_pull warp_smooth square "
        "chart_warp chart_form chart_eq dgrad surj lift landing product_iff classification "
        "isometry_iff density volume dual"
    ),
    "Pair.Local": "metrical unit patch profiles oriented scale curl twist",
    "Pair.MetricEq": "jacobian bij",
    "Pair.Preserves": "reg",
    "Pair.Reg": "extend_map",
    "Pair.Scaling": "mixed lap grad_eq gen_eq norm",
    "Pair.Transfer": "eqAt",
    "Polar": (
        "gram rotate determinant norm extend of_rate bootstrap multiply trace axis regular "
        "reduce dmean mean_smooth slope_smooth"
    ),
    "Polar.Chart": (
        "ea form_odd at_center ed pd primitive even_metric even_form determinant length "
        "collapse trace axis"
    ),
    "Polar.EvenRay": "divide derivative rate descend",
    "Polar.Input": "regular smooth_inverse pull rotated",
    "Polar.OddRay": "divide",
    "Polar.Raw.Axis": "at_axis",
    "Polar.Raw.Geometry": (
        "dleft dright axis_left axis_right regular inverse_cont ddistance smooth_gamma "
        "radial_pull smooth_beta pull good_norm normal_good dvolume strict inverse inside"
    ),
    "Polar.Raw.Geometry.Good": "change rate dr descend",
    "PositiveReduction": "energy entryP entryY flux positive_affine base",
    "PositiveTwist": "twist_conserved omega_deriv twist_sq",
    "PositiveUnique": "gram",
    "Resolution": "complete quotient isometries from_scalar from_original non_kerr",
    "Ricci": (
        "disk_smooth disk_pull disk_extension smooth_of_components curvature_cont extend "
        "formula nonsingular frame_inj frame_back equations dg_field jets polarized "
        "polar_invertible twist_acc regular atlas scale_connection scale_R rescale "
        "unnormalized change_frame of_frame pull"
    ),
    "Ricci.Equations": "components trace",
    "Ricci.Jets": "dual contract einstein",
    "Ricci.Nonsingular": "dual",
    "Ricci.ProfileData": "derivative derivative₂ eval eval1 good",
    "Ricci.Pull": "tensor covariance einstein wedge",
    "Ricci.Rate": "second div",
    "Ricci.Values": "expanded",
    "Section": (
        "first_transform second_transform radial_transform angular_transform "
        "form_transform split_coefficient angular_norm base_term recover_coefficient "
        "inverse_mul christoffel trace_zero apply_angles reversible differential "
        "left_inverse field section_form section_metric pullback ri_mixed ri_angular "
        "ri_radial cov_radial cov_angular cov_mixed gram_ricci"
    ),
    "Section.Equations": "constant integrate choose tensor entry trace nonzero",
    "Section.HorizonEquation": "reduction orient",
    "Spherical": (
        "respect acts joint effective bijective fundamental topology on_sphere simple "
        "compact local_paths rotation_preserves torus patch_simple punctured round_simple "
        "stabilizer primitive_left primitive_right slice determinant kernel hausdorff "
        "paths two_patches"
    ),
    "Sturm": (
        "spectrum affine homogeneous threshold flux_eq of_flux primitive_wave raise "
        "exact_spectrum interleaving count_derivative count_ends"
    ),
    "Sturm.Wave": "next drop spectrum",
    "Throat": (
        "varying_leaf label varying_labels disk_lift atlas_classification atlas_existence "
        "chart regular_iff regular_connected constant_pair meets homogeneous_leaf "
        "constant_labels determine propagate extend compact tube nearby constant_base "
        "patch whole necessity classification global_existence regular uniform formula"
    ),
    "Throat.AtlasTest": "lift_regular restrict",
    "Throat.Preserves": "local_lifts whole",
    "Walk": (
        "axis_piece pieces at_zero end_test attach assemble after from_increment identical "
        "interior_good principal_piece direction_nonzero axis_rank middle singular build"
    ),
    "Walk.Arc": "cont projection parametrization inner outer",
    "Walk.Fits": "mono",
    "Walk.Local": "here congr translate interior",
    "Walk.Sign": "square lt",
    "Walk.Track": (
        "full_boundary boundary evaluate inner foot endpoint smooth free definite gram "
        "represent read cont inc positive image forward inverse path_cont project middle"
    ),
    "Witness": "exists_solution",
    "Witness.IncreasingSecond": "excludes orientation no_patch no_horizon no_quotients labels",
}
TARGETS = [f"PC3461.{ns}.{name}" for ns, names in AUDIT.items() for name in names.split()]


def build_and_check(directory):
    # Only the freshly checked Comparison module is brought into this build.
    shutil.copyfile(OFFICIAL / "audit/Comparison.olean", directory / "Comparison.olean")
    os.environ["LEAN_PATH"] += os.pathsep + str(directory)

    def compile_module(module):
        source = directory / (module + ".lean")
        shutil.copyfile(HERE / source.name, source)
        output = checked(["lean", "-DwarningAsError=true", "-o", module + ".olean",
                          source.name], directory)
        print(source.name, "SHA256", sha256(source.read_bytes()).hexdigest(), flush=True)
        return output

    outputs = []
    with ThreadPoolExecutor(max_workers=7) as pool:
        for level in LEVELS:
            for output in pool.map(compile_module, level):
                print(output, end="", flush=True)
                outputs.append(output)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", "\n".join(outputs))
    names = {name for name, _ in reports}
    if names != set(TARGETS) or len(reports) != len(TARGETS):
        raise SystemExit(f"Unexpected axiom reports: {names ^ set(TARGETS)}")
    for name, deps in reports:
        if set(re.split(r",\s*", deps.strip())) - PERMITTED:
            raise SystemExit("Unexpected axioms for " + name)
    print(f"PASS  {len(reports)} global metric and isometry axiom reports", flush=True)
    module = "NegativeBranches"
    log = checked(["leanchecker", "--verbose", module], directory)
    if "replaying " + module not in log:
        raise SystemExit("Missing kernel replay of " + module)
    print("PASS  kernel replay of " + module, flush=True)
    replay(directory, module, TARGETS)


def main():
    print("Rechecking challenge definitions, statement and base module", flush=True)
    base = checked([sys.executable, "-B", "lean/verify.py"], HERE.parent)
    if "PASS  kernel replay of local proofs" not in base:
        raise SystemExit("Missing kernel replay of Comparison")
    print("PASS  fresh build and kernel replay of Comparison")
    environment()
    audit = OFFICIAL / "audit"
    print("Comparison.lean SHA256", sha256((audit / "Comparison.lean").read_bytes()).hexdigest(),
          flush=True)
    with TemporaryDirectory(dir=audit) as directory:
        build_and_check(Path(directory))


if __name__ == "__main__":
    main()
