#!/usr/bin/env bash
# Run with --fresh to rebuild the project from source in an isolated directory.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}"
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lean --version
python3 audit/snapshot.py
python3 scripts/intervals.py --check
python3 ../reproduce.py

tmp=$(mktemp -d "${TMPDIR:-/tmp}/ising-paper-audit.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
case "${1:-}" in
  --fresh)
    mkdir -p "$tmp/project/.lake"
    ln -s "$PWD/.lake/packages" "$tmp/project/.lake/packages"
    cp -R Magnetization Magnetization.lean Audit.lean lake-manifest.json lakefile.toml \
      lean-toolchain audit "$tmp/project/"
    cd "$tmp/project"
    ;;
  "") ;;
  *) echo "Usage: $0 [--fresh]" >&2; exit 2 ;;
esac
lake build
lake env lean Audit.lean
mkdir -p "$tmp/obj/audit"
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp/obj:$paths"
modules=(Magnetization)
for src in audit/*.lean; do
  name=$(basename "$src" .lean)
  modules+=("audit.$name")
  lean -DwarningAsError=true -o "$tmp/obj/audit/$name.olean" "$src"
done
# leanexport follows dependencies, including proofs in the pinned packages.
roots=(
  Magnetization.main_theorem
  Magnetization.spontaneous_magnetization
  Magnetization.spontaneous_magnetization_counting
  Magnetization.grid_estimate
  Magnetization.uniform_limit
  Magnetization.moving_limit
  Magnetization.ordered_positivity
  Magnetization.continuous_spontaneous
  Magnetization.response_couplings
  Magnetization.field_response_estimate
  Magnetization.high_field_expansion
  Magnetization.polynomial_identity
  Magnetization.half_plane_fields
  Magnetization.eval_row_integral
  Magnetization.nbWeight_average
  Magnetization.bernstein_row
  Magnetization.pair_average
  Magnetization.Pairs.wang_limit
  Magnetization.wang_limit
  Magnetization.Separation.separation
  Magnetization.Separation.both_evaluated_limits
  Magnetization.Certificate.stabilization
  Magnetization.Certificate.cubic_disk
  Magnetization.Certificate.G_growth
  Magnetization.Certificate.plus_magnetization_limit
  IsingGalois.pressure_in_magnetic_field
  IsingGalois.magnetization_formula
  IsingGalois.zero_field_remainder
  Magnetization.Certificate.Outer.outer_comparison
  Magnetization.Certificate.plus_degree
  Magnetization.Certificate.torus_degree
  Magnetization.response_upper_explicit
  Magnetization.wang_comparison_limit
  Magnetization.wang_comparison_gt_one
  Magnetization.nbWeight_mass
  Magnetization.nbWeight_mean
  Magnetization.column_eq_floor_mean
  Magnetization.order_two
  Magnetization.order_two_weights
  Magnetization.ordinary_limit_of_continuity
  Magnetization.finite_prescription
  Magnetization.Pairs.independent_slots
  Magnetization.Pairs.independent_empties
  Magnetization.Pairs.marks_mass
  Magnetization.Pairs.conditional_uniform
  Magnetization.Pairs.conditional_probability
  Magnetization.Pairs.conditional_wang
  Magnetization.Pairs.stopMass_some
  Magnetization.Pairs.stopMass_none
  Magnetization.Pairs.unconditional_entry
  Magnetization.Separation.order_64
  Magnetization.Separation.evaluated_exponential
  Magnetization.Separation.rank_variance
  Magnetization.Figure.ordinates
  Magnetization.Figure.legend
  Magnetization.Certificate.Tangents.scaled_tangent_margins
  Magnetization.Certificate.Tangents.least_tangent_margin
  Magnetization.Certificate.Printed.polynomial_minima
  Magnetization.Certificate.Printed.worked_minimum
  Magnetization.order_two_entries
  Magnetization.order_two_tail
  Magnetization.plus_activity_zero_free
  Magnetization.plus_activity_series
  Magnetization.plus_cube_series_limit
  Magnetization.plusSpatialMean_eq_eulerMean
  Magnetization.tendsto_plus_eulerMean
  Magnetization.plus_cube_limits
  Magnetization.plusStateMean_eq_series
  Magnetization.tendsto_plusMagM
  Magnetization.tendsto_torusRootMeasure
  Magnetization.torusRootMeasure_fourier_stable
  Magnetization.bulkRootMeasure_cos
  Magnetization.tendsto_torusHolMag_iteratedDeriv
  Magnetization.holMag_series_derivatives
  Magnetization.torusHolMag_series_derivatives
  Magnetization.holMag_iteratedDeriv_real
  Magnetization.tendsto_periodic_iteratedDeriv
  Magnetization.angularResidual_response
  Magnetization.holMag_poisson_closed
  Magnetization.holMag_minimum
  Magnetization.bulk_activity_pressure
  Magnetization.holMag_cold
  Magnetization.uniform_response_flow
  Magnetization.torus_variance_test_weighted
  Magnetization.SpinGraph.ghostPairInsertion_conditional
  Magnetization.SpinGraph.normalized_two_copy
  Magnetization.RC.Z_spin
  Magnetization.RC.pair_ratio
  Magnetization.RC.mean_ratio
  Magnetization.RC.conditional_plus
  Magnetization.RC.conditional_minus
  Magnetization.RC.vacuum_colour_count
  Magnetization.RC.connected_double_eq
  Magnetization.RC.labelled_weight
  Magnetization.RC.ghost_labelled
  Magnetization.RC.allocations_switch
  Magnetization.RC.exchange_involutive
  Magnetization.RC.exchange_sources
  Magnetization.RC.exchange_other_sources
  Magnetization.RC.allocations_exchange
  Magnetization.RC.switch_ghost
  Magnetization.RC.cov_disconnected
  Magnetization.RC.unit_mass_exact
  Magnetization.RC.unit_mass_full
  Magnetization.RC.mass_bound
  Magnetization.RC.first_entrance
  Magnetization.RC.piece_eq
  Magnetization.RC.cov_pieces
  Magnetization.RC.covariance
  Magnetization.RC.w_eq_mass
  Magnetization.RC.L_eq_link
  Magnetization.RC.U_eq_ghost
  Magnetization.RC.chi
  Magnetization.RC.torus_chi
  Magnetization.RC.torus_mass_bound
  Magnetization.RC.torus_ghost
  Magnetization.RC.torus_covariance
  Magnetization.RC.D_sum
  Magnetization.RC.D_eq_miss
  Magnetization.RC.p_eq_ghostProbability
  Magnetization.RC.p_sum
  Magnetization.RC.D_affinity
  Magnetization.RC.two_copy_current
  Magnetization.RC.insertion_current
  Magnetization.RC.D_le_affinity
  Magnetization.RC.D_variance_test
  Magnetization.RC.torus_test
  Magnetization.RC.torus_test_green
  Magnetization.Fourier.lap_energy_edges
  Magnetization.Fourier.green_eq_sum
  Magnetization.Fourier.lap_solve
  Magnetization.Fourier.solve_lap
  Magnetization.Fourier.sum_solve
  Magnetization.Fourier.solve_const
  Magnetization.Fourier.mgf
  Magnetization.Fourier.infrared
  Magnetization.Fourier.symbol_lower
  Magnetization.Fourier.integrand_integrableOn
  Magnetization.Fourier.integral_norm_integrand_near_zero
  Magnetization.Fourier.mesh_low_frequency_le
  Magnetization.Fourier.mesh_limit
  Magnetization.Fourier.green_coeff
  Magnetization.Fourier.green_cosh_comparable
  Magnetization.Fourier.green_tendsto
  Magnetization.Fourier.D_real
  Magnetization.Fourier.D_decay
  Magnetization.Fourier.constant_mode
  Magnetization.Fourier.constant_mode_of_limit
  Magnetization.Fourier.green_form_limit
  Magnetization.Fourier.infrared_limit
  Magnetization.AppendixA.components
  Magnetization.AppendixA.susceptibility_radius
  Magnetization.AppendixA.response_estimate
  PaperAudit.physical_limits
  PaperAudit.endpoints
  PaperAudit.response_lub
  PaperAudit.boxed
  PaperAudit.uniform_error
  PaperAudit.grid_error
  PaperAudit.appendix_A
  PaperAudit.spin_limits
  PaperAudit.all_moments
  PaperAudit.activity_eq_boundary
  PaperAudit.activity_zero
  PaperAudit.frequency_inner
  PaperAudit.frequency_outer
  PaperAudit.wang_floor_limit
  PaperAudit.real_block
  PaperAudit.complex_block
  PaperAudit.block_derivatives
  PaperAudit.derivative_sup
  PaperAudit.block_inversion
  PaperAudit.llqs_expansion
  PaperAudit.polynomial_unique
  PaperAudit.dini_response
)
printf 'Exporting %d roots with their transitive dependencies.\n' "${#roots[@]}"
leanexport "${modules[@]}" -- "${roots[@]}" | nanoda_bin audit/nanoda.json
