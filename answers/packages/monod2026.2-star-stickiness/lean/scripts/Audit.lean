module
public meta import Lean.Elab.Command
import all StarStickiness
import all StarStickiness.Active
import all StarStickiness.Admixture
import all StarStickiness.Basic
import all StarStickiness.Boundary
import all StarStickiness.Candidate
import all StarStickiness.Cone
import all StarStickiness.ConeCosts
import all StarStickiness.ConeEssential
import all StarStickiness.ConeLaw
import all StarStickiness.Contacts
import all StarStickiness.Derivative
import all StarStickiness.Directions
import all StarStickiness.Essential
import all StarStickiness.Exchangeable
import all StarStickiness.Exclusion
import all StarStickiness.ExclusionTests
import all StarStickiness.Extremal
import all StarStickiness.Faces
import all StarStickiness.FanExistence
import all StarStickiness.FanMean
import all StarStickiness.FanMoment
import all StarStickiness.FanRay
import all StarStickiness.FanTies
import all StarStickiness.FanUnique
import all StarStickiness.Flow
import all StarStickiness.Growth
import all StarStickiness.Hull
import all StarStickiness.IID
import all StarStickiness.Law
import all StarStickiness.LawCandidate
import all StarStickiness.Layers
import all StarStickiness.Margins
import all StarStickiness.Model
import all StarStickiness.Modulus
import all StarStickiness.Moments
import all StarStickiness.Neighbourhood
import all StarStickiness.Orbit
import all StarStickiness.Pairs
import all StarStickiness.Persistence
import all StarStickiness.Population
import all StarStickiness.Projection
import all StarStickiness.Radial
import all StarStickiness.Rate
import all StarStickiness.Ray
import all StarStickiness.Risk
import all StarStickiness.Scores
import all StarStickiness.Solution
import all StarStickiness.Stations
import all StarStickiness.Stickiness
import all StarStickiness.StrongLaw
import all StarStickiness.Tangent
import all StarStickiness.Tight
import all StarStickiness.TreeFan
import all StarStickiness.Triangle
import all StarStickiness.Unique
import all StarStickiness.Variance
import all StarStickiness.ZeroSlope

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("lem:completion", ``StarStickinessDraft.completing_pairs_reduces_slope),
   ("thm:criterion", ``StarStickinessDraft.rooted_star_cut_criterion),
   ("thm:allocation", ``StarStickinessDraft.optimal_star_iff_balanced_allocation),
   ("thm:ties", ``StarStickinessDraft.nonunique_star_iff_closed_partition),
   ("thm:ties", ``StarStickinessDraft.positive_star_atom_implies_uniqueness),
   ("thm:exchange", ``StarStickinessDraft.exchangeable_ambient_star_margin),
   ("thm:strong", ``StarStickinessDraft.eventual_empirical_star),
   ("lem:projection", ``StarStickinessDraft.sample_exists),
   ("lem:projection", ``StarStickinessDraft.qp_certificate),
   ("lem:ray", ``StarStickinessDraft.ray_distance),
   ("lem:ray", ``StarStickinessDraft.ray_loss),
   ("lem:ray", ``StarStickinessDraft.population_derivative),
   ("lem:ambient", ``StarStickinessDraft.ambient_star_cut_criterion),
   ("lem:ambient", ``StarStickinessDraft.law_cut_criterion),
   ("lem:active", ``StarStickinessDraft.active_iff_ray),
   ("lem:active", ``StarStickinessDraft.active_zero),
   ("thm:criterion", ``StarStickinessDraft.optimal_iff_active),
   ("thm:criterion", ``StarStickinessDraft.optimal_iff_ambient),
   ("thm:criterion", ``StarStickinessDraft.population_criterion),
   ("thm:criterion", ``StarStickinessDraft.population_ambient),
   ("thm:modulus", ``StarStickinessDraft.sample_modulus),
   ("thm:modulus", ``StarStickinessDraft.law_modulus),
   ("thm:allocation", ``StarStickinessDraft.optimal_iff_allocation),
   ("thm:ties", ``StarStickinessDraft.candidate_atom_gap),
   ("thm:ties", ``StarStickinessDraft.nonunique_candidate),
   ("thm:ties", ``StarStickinessDraft.competitor_test),
   ("thm:essential", ``StarStickinessDraft.population_nonunique),
   ("thm:essential", ``StarStickinessDraft.population_test),
   ("thm:tight", ``StarStickinessDraft.tight_cut),
   ("thm:tight", ``StarStickinessDraft.strict_test),
   ("thm:tight", ``StarStickinessDraft.persistent_test),
   ("thm:iid", ``StarStickinessDraft.iid_eventual),
   ("thm:iid", ``StarStickinessDraft.iid_unique),
   ("thm:exchange", ``StarStickinessDraft.exchangeable_cut),
   ("thm:exchange", ``StarStickinessDraft.exchangeable_sharp_margin),
   ("thm:exchange", ``StarStickinessDraft.population_unique),
   ("thm:exchange", ``StarStickinessDraft.exchangeable_partition),
   ("thm:exchange", ``StarStickinessDraft.exchangeable_rooted_margin),
   ("thm:strong", ``StarStickinessDraft.ae_exchangeable_empirical),
   ("thm:strong", ``StarStickinessDraft.ae_rooted_empirical),
   ("lem:fan", ``StarStickinessDraft.palm_membership),
   ("lem:fan", ``StarStickinessDraft.tests_finite),
   ("lem:elementary", ``StarStickinessDraft.finite_tests),
   ("lem:fanray", ``StarStickinessDraft.along_distance),
   ("lem:fanray", ``StarStickinessDraft.along_loss),
   ("thm:cone", ``StarStickinessDraft.cone_criterion),
   ("thm:conetie", ``StarStickinessDraft.cone_tie),
   ("thm:qp", ``StarStickinessDraft.cone_qp),
   ("thm:qp", ``StarStickinessDraft.cone_sample_exists),
   ("thm:qp", ``StarStickinessDraft.fan_sample_exists),
   ("thm:enumerate", ``StarStickinessDraft.candidates_finite),
   ("thm:enumerate", ``StarStickinessDraft.candidate_exists),
   ("thm:enumerate", ``StarStickinessDraft.finite_fan),
   ("thm:polyhedra", ``StarStickinessDraft.fan_polyhedra),
   ("lem:fanmoment", ``StarStickinessDraft.fan_derivative),
   ("lem:fanmoment", ``StarStickinessDraft.cone_law_exists),
   ("lem:fanmoment", ``StarStickinessDraft.fan_law_exists),
   ("thm:conelaw", ``StarStickinessDraft.cone_margin),
   ("thm:conelaw", ``StarStickinessDraft.cone_law_criterion),
   ("thm:lawtie", ``StarStickinessDraft.cone_law_tie),
   ("thm:fanmean", ``StarStickinessDraft.iid_fan_mean),
   ("thm:fanunique", ``StarStickinessDraft.iid_fan_unique),
   ("thm:perturb", ``StarStickinessDraft.perturb_criterion),
   ("thm:witness", ``StarStickinessDraft.iid_witness),
   ("thm:pull", ``StarStickinessDraft.iid_pull_criterion),
   ("thm:sharp", ``StarStickinessDraft.extremal_orbit),
   ("thm:budget", ``StarStickinessDraft.constant_replacement),
   ("thm:budget", ``StarStickinessDraft.contamination),
   ("thm:tangent", ``StarStickinessDraft.tangent_strict),
   ("thm:tangent", ``StarStickinessDraft.tangent_sign),
   ("thm:variance", ``StarStickinessDraft.variance_bound),
   ("thm:variance", ``StarStickinessDraft.finite_variance),
   ("thm:variance", ``StarStickinessDraft.variance_global),
   ("lem:exclusion", ``StarStickinessDraft.exclusion_tests),
   ("thm:sampling", ``StarStickinessDraft.sampling_tests),
   ("thm:risk", ``StarStickinessDraft.sampling_bound),
   ("thm:perturb", ``StarStickinessDraft.positive_perturbations),
   ("thm:neighbourhood", ``StarStickinessDraft.palm_translation),
   ("thm:neighbourhood", ``StarStickinessDraft.palm_breakdown),
   ("lem:completion", ``StarStickinessDraft.Proofs.completing_pairs_reduces_slope),
   ("thm:criterion", ``StarStickinessDraft.Proofs.rooted_star_cut_criterion),
   ("thm:allocation", ``StarStickinessDraft.Proofs.optimal_star_iff_balanced_allocation),
   ("thm:ties", ``StarStickinessDraft.Proofs.nonunique_star_iff_closed_partition),
   ("thm:ties", ``StarStickinessDraft.Proofs.positive_star_atom_implies_uniqueness),
   ("thm:exchange", ``StarStickinessDraft.Proofs.exchangeable_ambient_star_margin),
   ("thm:strong", ``StarStickinessDraft.Proofs.eventual_empirical_star),
   ("lem:projection", ``StarStickinessDraft.Proofs.sample_exists),
   ("lem:projection", ``StarStickinessDraft.Proofs.qp_certificate),
   ("lem:ray", ``StarStickinessDraft.Proofs.ray_distance),
   ("lem:ray", ``StarStickinessDraft.Proofs.ray_loss),
   ("lem:ray", ``StarStickinessDraft.Proofs.population_derivative),
   ("lem:ambient", ``StarStickinessDraft.Proofs.ambient_star_cut_criterion),
   ("lem:ambient", ``StarStickinessDraft.Proofs.law_cut_criterion),
   ("lem:active", ``StarStickinessDraft.Proofs.active_iff_ray),
   ("lem:active", ``StarStickinessDraft.Proofs.active_zero),
   ("thm:criterion", ``StarStickinessDraft.Proofs.optimal_iff_active),
   ("thm:criterion", ``StarStickinessDraft.Proofs.optimal_iff_ambient),
   ("thm:criterion", ``StarStickinessDraft.Proofs.population_criterion),
   ("thm:criterion", ``StarStickinessDraft.Proofs.population_ambient),
   ("thm:modulus", ``StarStickinessDraft.Proofs.sample_modulus),
   ("thm:modulus", ``StarStickinessDraft.Proofs.law_modulus),
   ("thm:allocation", ``StarStickinessDraft.Proofs.optimal_iff_allocation),
   ("thm:ties", ``StarStickinessDraft.Proofs.candidate_atom_gap),
   ("thm:ties", ``StarStickinessDraft.Proofs.nonunique_candidate),
   ("thm:ties", ``StarStickinessDraft.Proofs.competitor_test),
   ("thm:essential", ``StarStickinessDraft.Proofs.population_nonunique),
   ("thm:essential", ``StarStickinessDraft.Proofs.population_test),
   ("thm:tight", ``StarStickinessDraft.Proofs.tight_cut),
   ("thm:tight", ``StarStickinessDraft.Proofs.strict_test),
   ("thm:tight", ``StarStickinessDraft.Proofs.persistent_test),
   ("thm:iid", ``StarStickinessDraft.Proofs.iid_eventual),
   ("thm:iid", ``StarStickinessDraft.Proofs.iid_unique),
   ("thm:exchange", ``StarStickinessDraft.Proofs.exchangeable_cut),
   ("thm:exchange", ``StarStickinessDraft.Proofs.exchangeable_sharp_margin),
   ("thm:exchange", ``StarStickinessDraft.Proofs.population_unique),
   ("thm:exchange", ``StarStickinessDraft.Proofs.exchangeable_partition),
   ("thm:exchange", ``StarStickinessDraft.Proofs.exchangeable_rooted_margin),
   ("thm:strong", ``StarStickinessDraft.Proofs.ae_exchangeable_empirical),
   ("thm:strong", ``StarStickinessDraft.Proofs.ae_rooted_empirical),
   ("lem:fan", ``StarStickinessDraft.Proofs.palm_membership),
   ("lem:fan", ``StarStickinessDraft.Proofs.tests_finite),
   ("lem:elementary", ``StarStickinessDraft.Proofs.finite_tests),
   ("lem:fanray", ``StarStickinessDraft.Proofs.along_distance),
   ("lem:fanray", ``StarStickinessDraft.Proofs.along_loss),
   ("thm:cone", ``StarStickinessDraft.Proofs.cone_criterion),
   ("thm:conetie", ``StarStickinessDraft.Proofs.cone_tie),
   ("thm:qp", ``StarStickinessDraft.Proofs.cone_qp),
   ("thm:qp", ``StarStickinessDraft.Proofs.cone_sample_exists),
   ("thm:qp", ``StarStickinessDraft.Proofs.fan_sample_exists),
   ("thm:enumerate", ``StarStickinessDraft.Proofs.candidates_finite),
   ("thm:enumerate", ``StarStickinessDraft.Proofs.candidate_exists),
   ("thm:enumerate", ``StarStickinessDraft.Proofs.finite_fan),
   ("thm:polyhedra", ``StarStickinessDraft.Proofs.fan_polyhedra),
   ("lem:fanmoment", ``StarStickinessDraft.Proofs.fan_derivative),
   ("lem:fanmoment", ``StarStickinessDraft.Proofs.cone_law_exists),
   ("lem:fanmoment", ``StarStickinessDraft.Proofs.fan_law_exists),
   ("thm:conelaw", ``StarStickinessDraft.Proofs.cone_margin),
   ("thm:conelaw", ``StarStickinessDraft.Proofs.cone_law_criterion),
   ("thm:lawtie", ``StarStickinessDraft.Proofs.cone_law_tie),
   ("thm:fanmean", ``StarStickinessDraft.Proofs.iid_fan_mean),
   ("thm:fanunique", ``StarStickinessDraft.Proofs.iid_fan_unique),
   ("thm:perturb", ``StarStickinessDraft.Proofs.perturb_criterion),
   ("thm:witness", ``StarStickinessDraft.Proofs.iid_witness),
   ("thm:pull", ``StarStickinessDraft.Proofs.iid_pull_criterion),
   ("thm:sharp", ``StarStickinessDraft.Proofs.extremal_orbit),
   ("thm:budget", ``StarStickinessDraft.Proofs.constant_replacement),
   ("thm:budget", ``StarStickinessDraft.Proofs.contamination),
   ("thm:tangent", ``StarStickinessDraft.Proofs.tangent_strict),
   ("thm:tangent", ``StarStickinessDraft.Proofs.tangent_sign),
   ("thm:variance", ``StarStickinessDraft.Proofs.variance_bound),
   ("thm:variance", ``StarStickinessDraft.Proofs.finite_variance),
   ("thm:variance", ``StarStickinessDraft.Proofs.variance_global),
   ("lem:exclusion", ``StarStickinessDraft.Proofs.exclusion_tests),
   ("thm:sampling", ``StarStickinessDraft.Proofs.sampling_tests),
   ("thm:risk", ``StarStickinessDraft.Proofs.sampling_bound),
   ("thm:perturb", ``StarStickinessDraft.Proofs.positive_perturbations),
   ("thm:neighbourhood", ``StarStickinessDraft.Proofs.palm_translation),
   ("thm:neighbourhood", ``StarStickinessDraft.Proofs.palm_breakdown),
   ("lem:projection", ``StarStickinessDraft.projection_ultra),
   ("lem:projection", ``StarStickinessDraft.projection_distance),
   ("lem:projection", ``StarStickinessDraft.projection_loss),
   ("lem:support", ``StarStickinessDraft.distance_support),
   ("lem:support", ``StarStickinessDraft.linear_lower),
   ("lem:support", ``StarStickinessDraft.loss_support),
   ("lem:support", ``StarStickinessDraft.law_linear),
   ("lem:support", ``StarStickinessDraft.law_gap),
   ("lem:support", ``StarStickinessDraft.same_distances),
   ("lem:ambient", ``StarStickinessDraft.ambient_margin),
   ("lem:ambient", ``StarStickinessDraft.law_margin),
   ("lem:ambient", ``StarStickinessDraft.law_tie),
   ("lem:active", ``StarStickinessDraft.away_max_active),
   ("lem:active", ``StarStickinessDraft.max_transfer),
   ("lem:active", ``StarStickinessDraft.low_partition),
   ("lem:closure", ``StarStickinessDraft.hull_spec),
   ("lem:closure", ``StarStickinessDraft.hull_minimal),
   ("lem:closure", ``StarStickinessDraft.seed_test),
   ("lem:completion", ``StarStickinessDraft.feasibleHull_cut),
   ("lem:completion", ``StarStickinessDraft.feasibleHull_active),
   ("lem:completion", ``StarStickinessDraft.enlarge_active),
   ("lem:completion", ``StarStickinessDraft.enlarge_slope),
   ("thm:criterion", ``StarStickinessDraft.rooted_margin),
   ("thm:criterion", ``StarStickinessDraft.partition_cuts),
   ("thm:criterion", ``StarStickinessDraft.rooted_ambient),
   ("thm:allocation", ``StarStickinessDraft.allocation_ambient),
   ("thm:ties", ``StarStickinessDraft.closed_nonincrease),
   ("thm:essential", ``StarStickinessDraft.law_closed_ray),
   ("lem:sign", ``StarStickinessDraft.iid_sign),
   ("lem:sign", ``StarStickinessDraft.iid_hits),
   ("lem:sign", ``StarStickinessDraft.iid_positive),
   ("lem:orbit", ``StarStickinessDraft.orbit_counts),
   ("lem:orbit", ``StarStickinessDraft.minimum_average),
   ("lem:orbit", ``StarStickinessDraft.orbit_cut),
   ("lem:orbit", ``StarStickinessDraft.orbit_slope),
   ("lem:boundary", ``StarStickinessDraft.boundary_size),
   ("lem:boundary", ``StarStickinessDraft.partition_orbit),
   ("thm:strong", ``StarStickinessDraft.ae_empirical_slopes),
   ("lem:fan", ``StarStickinessDraft.eventually_fits),
   ("lem:fan", ``StarStickinessDraft.elementary_finite),
   ("lem:fan", ``StarStickinessDraft.tangent_segment),
   ("lem:fan", ``StarStickinessDraft.normalize_coarser),
   ("lem:elementary", ``StarStickinessDraft.affinePieces.elementary_le),
   ("lem:elementary", ``StarStickinessDraft.score_pieces),
   ("thm:cone", ``StarStickinessDraft.pointwise_gap),
   ("thm:cone", ``StarStickinessDraft.finite_gap),
   ("thm:cone", ``StarStickinessDraft.finite_ray_bound),
   ("thm:cone", ``StarStickinessDraft.along_necessary),
   ("thm:conetie", ``StarStickinessDraft.cone_atom),
   ("thm:conetie", ``StarStickinessDraft.cone_strict),
   ("thm:conetie", ``StarStickinessDraft.cone_flat),
   ("thm:conetie", ``StarStickinessDraft.displacement_zeros),
   ("thm:qp", ``StarStickinessDraft.cone_argmin),
   ("thm:enumerate", ``StarStickinessDraft.Best.stationary),
   ("thm:enumerate", ``StarStickinessDraft.Best.extend),
   ("thm:enumerate", ``StarStickinessDraft.same_slack_radii),
   ("thm:enumerate", ``StarStickinessDraft.largest_binding),
   ("thm:enumerate", ``StarStickinessDraft.finite_optimization),
   ("thm:polyhedra", ``StarStickinessDraft.cone_radii),
   ("lem:fanmoment", ``StarStickinessDraft.fan_score_measurable),
   ("lem:fanmoment", ``StarStickinessDraft.fan_score_integrable),
   ("lem:fanmoment", ``StarStickinessDraft.delta_integrable),
   ("lem:fanmoment", ``StarStickinessDraft.fan_continuous),
   ("thm:conelaw", ``StarStickinessDraft.integral_pieces),
   ("thm:conelaw", ``StarStickinessDraft.integral_lower),
   ("thm:lawtie", ``StarStickinessDraft.cone_law_radii),
   ("thm:lawtie", ``StarStickinessDraft.cone_law_monotone),
   ("thm:lawtie", ``StarStickinessDraft.cone_law_nonincrease),
   ("lem:exclusion", ``StarStickinessDraft.far_cost),
   ("lem:exclusion", ``StarStickinessDraft.near_cost),
   ("lem:exclusion", ``StarStickinessDraft.iid_exclusion),
   ("thm:fanmean", ``StarStickinessDraft.iid_incident),
   ("thm:fanmean", ``StarStickinessDraft.iid_local_sign),
   ("thm:fanmean", ``StarStickinessDraft.iid_score_sign),
   ("thm:fanmean", ``StarStickinessDraft.iid_delta_sign),
   ("thm:fanmean", ``StarStickinessDraft.iid_same),
   ("thm:fanunique", ``StarStickinessDraft.iid_sharp),
   ("thm:fanunique", ``StarStickinessDraft.fan_unique_law),
   ("thm:fanunique", ``StarStickinessDraft.fan_unique_necessary),
   ("thm:fanunique", ``StarStickinessDraft.iid_strict_cone),
   ("thm:perturb", ``StarStickinessDraft.sharp_growth),
   ("thm:perturb", ``StarStickinessDraft.growth_perturbs),
   ("thm:perturb", ``StarStickinessDraft.perturb_sharp),
   ("thm:budget", ``StarStickinessDraft.law_upper),
   ("thm:perturb", ``StarStickinessDraft.law_coercive),
   ("thm:tangent", ``StarStickinessDraft.sign_aux),
   ("thm:sharp", ``StarStickinessDraft.outlier_score),
   ("thm:sharp", ``StarStickinessDraft.point_average),
   ("lem:fan", ``StarStickinessDraft.coarser.order),
   ("lem:fan", ``StarStickinessDraft.coarser.tangent),
   ("lem:fan", ``StarStickinessDraft.unit_radius),
   ("lem:fan", ``StarStickinessDraft.normalize_unit),
   ("lem:delta", ``StarStickinessDraft.delta_bound),
   ("lem:delta", ``StarStickinessDraft.delta_coercive),
   ("lem:orbit", ``StarStickinessDraft.pair_average),
   ("lem:radial", ``StarStickinessDraft.positive_pieces),
   ("lem:radial", ``StarStickinessDraft.radial_pieces),
   ("lem:radial", ``StarStickinessDraft.positive_moments),
   ("lem:radial", ``StarStickinessDraft.radial_moments),
   ("lem:radial", ``StarStickinessDraft.radial_bound),
   ("lem:radial", ``StarStickinessDraft.radial_mean),
   ("lem:radial", ``StarStickinessDraft.radial_lower),
   ("lem:fan", ``StarStickinessDraft.finite_floor),
   ("thm:perturb", ``StarStickinessDraft.outer_margin),
   ("thm:sampling", ``StarStickinessDraft.radial_tests),
   ("thm:risk", ``StarStickinessDraft.lower_tail),
   ("thm:neighbourhood", ``StarStickinessDraft.pendant_direction)]

elab "#audit_stickiness" : command => do
  let env ← getEnv
  let included : List Name := [`StarStickiness, `StarStickiness.Active, `StarStickiness.Admixture, `StarStickiness.Basic, `StarStickiness.Boundary, `StarStickiness.Candidate, `StarStickiness.Cone, `StarStickiness.ConeCosts, `StarStickiness.ConeEssential, `StarStickiness.ConeLaw, `StarStickiness.Contacts, `StarStickiness.Derivative, `StarStickiness.Directions, `StarStickiness.Essential, `StarStickiness.Exchangeable, `StarStickiness.Exclusion, `StarStickiness.ExclusionTests, `StarStickiness.Extremal, `StarStickiness.Faces, `StarStickiness.FanExistence, `StarStickiness.FanMean, `StarStickiness.FanMoment, `StarStickiness.FanRay, `StarStickiness.FanTies, `StarStickiness.FanUnique, `StarStickiness.Flow, `StarStickiness.Growth, `StarStickiness.Hull, `StarStickiness.IID, `StarStickiness.Law, `StarStickiness.LawCandidate, `StarStickiness.Layers, `StarStickiness.Margins, `StarStickiness.Model, `StarStickiness.Modulus, `StarStickiness.Moments, `StarStickiness.Neighbourhood, `StarStickiness.Orbit, `StarStickiness.Pairs, `StarStickiness.Persistence, `StarStickiness.Population, `StarStickiness.Projection, `StarStickiness.Radial, `StarStickiness.Rate, `StarStickiness.Ray, `StarStickiness.Risk, `StarStickiness.Scores, `StarStickiness.Solution, `StarStickiness.Stations, `StarStickiness.Stickiness, `StarStickiness.StrongLaw, `StarStickiness.Tangent, `StarStickiness.Tight, `StarStickiness.TreeFan, `StarStickiness.Triangle, `StarStickiness.Unique, `StarStickiness.Variance, `StarStickiness.ZeroSlope]
  let required : List Name := [`StarStickinessDraft.completing_pairs_reduces_slope, `StarStickinessDraft.rooted_star_cut_criterion, `StarStickinessDraft.optimal_star_iff_balanced_allocation, `StarStickinessDraft.nonunique_star_iff_closed_partition, `StarStickinessDraft.positive_star_atom_implies_uniqueness, `StarStickinessDraft.exchangeable_ambient_star_margin, `StarStickinessDraft.eventual_empirical_star, `StarStickinessDraft.sample_exists, `StarStickinessDraft.qp_certificate, `StarStickinessDraft.ray_distance, `StarStickinessDraft.ray_loss, `StarStickinessDraft.population_derivative, `StarStickinessDraft.ambient_star_cut_criterion, `StarStickinessDraft.law_cut_criterion, `StarStickinessDraft.active_iff_ray, `StarStickinessDraft.active_zero, `StarStickinessDraft.optimal_iff_active, `StarStickinessDraft.optimal_iff_ambient, `StarStickinessDraft.population_criterion, `StarStickinessDraft.population_ambient, `StarStickinessDraft.sample_modulus, `StarStickinessDraft.law_modulus, `StarStickinessDraft.optimal_iff_allocation, `StarStickinessDraft.candidate_atom_gap, `StarStickinessDraft.nonunique_candidate, `StarStickinessDraft.competitor_test, `StarStickinessDraft.population_nonunique, `StarStickinessDraft.population_test, `StarStickinessDraft.tight_cut, `StarStickinessDraft.strict_test, `StarStickinessDraft.persistent_test, `StarStickinessDraft.iid_eventual, `StarStickinessDraft.iid_unique, `StarStickinessDraft.exchangeable_cut, `StarStickinessDraft.exchangeable_sharp_margin, `StarStickinessDraft.population_unique, `StarStickinessDraft.exchangeable_partition, `StarStickinessDraft.exchangeable_rooted_margin, `StarStickinessDraft.ae_exchangeable_empirical, `StarStickinessDraft.ae_rooted_empirical, `StarStickinessDraft.palm_membership, `StarStickinessDraft.tests_finite, `StarStickinessDraft.finite_tests, `StarStickinessDraft.along_distance, `StarStickinessDraft.along_loss, `StarStickinessDraft.cone_criterion, `StarStickinessDraft.cone_tie, `StarStickinessDraft.cone_qp, `StarStickinessDraft.cone_sample_exists, `StarStickinessDraft.fan_sample_exists, `StarStickinessDraft.candidates_finite, `StarStickinessDraft.candidate_exists, `StarStickinessDraft.finite_fan, `StarStickinessDraft.fan_polyhedra, `StarStickinessDraft.fan_derivative, `StarStickinessDraft.cone_law_exists, `StarStickinessDraft.fan_law_exists, `StarStickinessDraft.cone_margin, `StarStickinessDraft.cone_law_criterion, `StarStickinessDraft.cone_law_tie, `StarStickinessDraft.iid_fan_mean, `StarStickinessDraft.iid_fan_unique, `StarStickinessDraft.perturb_criterion, `StarStickinessDraft.iid_witness, `StarStickinessDraft.iid_pull_criterion, `StarStickinessDraft.extremal_orbit, `StarStickinessDraft.constant_replacement, `StarStickinessDraft.contamination, `StarStickinessDraft.tangent_strict, `StarStickinessDraft.tangent_sign, `StarStickinessDraft.variance_bound, `StarStickinessDraft.finite_variance, `StarStickinessDraft.variance_global, `StarStickinessDraft.exclusion_tests, `StarStickinessDraft.sampling_tests, `StarStickinessDraft.sampling_bound, `StarStickinessDraft.positive_perturbations, `StarStickinessDraft.palm_translation, `StarStickinessDraft.palm_breakdown]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#audit_stickiness
