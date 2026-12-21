import Target
import TileCount
import TileLower
import TileEntropy
import TileLimit

open Tiling Filter Topology

theorem wishpool_solution : wishpool_target_prop := by
  intro r hr
  refine ⟨2 * (-((2:ℝ)^r-1)/(2:ℝ)^r + (-Real.log r.factorial)/(2:ℝ)^r),?_⟩
  have h := ((center_limit hr).add ((log_choose_limit r).div_const ((2:ℝ)^r))).const_mul 2
  apply h.congr'
  filter_upwards [eventually_ge_atTop r] with d hd
  have e (j : ℕ) (hj : 1 ≤ j) : (2:ℝ)^(j-1) = 2^j / 2 := by
    rw [eq_div_iff (by norm_num),← pow_succ,Nat.sub_add_cancel hj]
  simp only [center,gkwN,e d (by omega),e r (by omega)]
  change 2 * ((Real.log (Z r d Set.univ) - (2:ℝ)^d / (2:ℝ)^r * Real.log (d.choose r)) /
      (2:ℝ)^d + (Real.log (d.choose r) - (r:ℝ)*Real.log d)/(2:ℝ)^r) =
    Real.log (Z r d Set.univ) / ((2:ℝ)^d / 2) - (r:ℝ) / ((2:ℝ)^r / 2) * Real.log d
  field_simp
  ring
