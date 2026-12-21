import TileCount
import TileLower
import TileEntropy

section
namespace Tiling
open scoped Classical
noncomputable section
variable {r d : ℕ}
abbrev Edge (r d : ℕ) := {B : Set (V d) // gkwCube B r}
def pts (e : Edge r d) := e.val.toFinset
def starAt (r : ℕ) (x : V d) := Finset.univ.filter (fun e : Edge r d => x ∈ pts e)
@[simp] lemma mem_pts (x : V d) (e : Edge r d) : x ∈ pts e ↔ x ∈ e.val := by simp [pts]
lemma size_pts (e : Edge r d) : (pts e).card = 2^r := by
  rw [pts,← Set.ncard_eq_toFinset_card']
  exact (size_of_face e.property).1

lemma degree (r : ℕ) (x : V d) : (starAt r x).card = d.choose r := by
  rw [← inc_card r x,← Finset.card_image_of_injective _ (Subtype.val_injective
    (p := fun B : Set (V d) => gkwCube B r))]
  congr 1
  ext B
  simp [incident,starAt,and_comm]

def collide (f : V d → Edge r d) (y : V d) :=
  (starAt r y).filter fun e => ∃ z ∈ pts e, z ≠ y ∧ z ∈ pts (f y)

lemma count_collide (f : V d → Edge r d) (y : V d)
    (hy : y ∈ pts (f y)) :
    (collide f y).card ≤ r * d.choose (r-1) := by
  obtain ⟨s,c,hs⟩ := face_of_mem ((mem_pts _ _).mp hy) (f y).property
  let L := Finset.powersetCard (r-1) (Finset.univ : Finset (Fin d))
  let encode := fun p : Fin d × Finset (Fin d) => face y (insert p.1 p.2)
  have sub : (collide f y).image Subtype.val ⊆ (s ×ˢ L).image encode := by
    intro B hB
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨ey,z,hz,ne,zz⟩ := Finset.mem_filter.mp he
    obtain ⟨t,k,ht⟩ := face_of_mem ((mem_pts _ _).mp (Finset.mem_filter.mp ey).2) e.property
    have a := (mem_pts _ _).mp hz
    have b := (mem_pts _ _).mp zz
    rw [ht] at a
    rw [hs] at b
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have u : i ∈ s := Classical.byContradiction fun h => hi (b i h)
    have v : i ∈ t := Classical.byContradiction fun h => hi (a i h)
    exact Finset.mem_image.mpr ⟨(i,t.erase i),
      Finset.mem_product.mpr ⟨u,Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,by rw [Finset.card_erase_of_mem v,k]⟩⟩,by
          simpa [encode,Finset.insert_erase v] using ht.symm⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  apply (Finset.card_le_card sub).trans
  apply Finset.card_image_le.trans
  simp [L,c]

end
end Tiling
end

section
namespace Tiling
open scoped Classical
noncomputable section
variable {r d : ℕ}

def bad (f : V d → Edge r d) (x : V d) : Finset (Edge r d) :=
  (starAt r x).filter fun e => ∃ y ∈ pts e, e ∈ collide f y

lemma safe (f : V d → Edge r d) (hm : ∀ x, x ∈ pts (f x))
    (x : V d) (e : Edge r d) (he : x ∈ pts e) (ok : e ∉ bad f x) :
    Set.InjOn f (↑((pts e).erase x) : Set (V d)) ∧
      ∀ y ∈ (pts e).erase x, f x ≠ f y := by
  have inj : Set.InjOn f (↑(pts e) : Set (V d)) := by
    intro y hy z hz eq
    by_contra ne
    apply ok
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,
      y,hy,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,z,hz,Ne.symm ne,?_⟩⟩
    rw [eq]
    exact hm z
  refine ⟨inj.mono (Finset.erase_subset _ _),?_⟩
  intro y hy eq
  exact (Finset.mem_erase.mp hy).1 (inj (Finset.mem_erase.mp hy).2 he eq.symm)

lemma cost (f : V d → Edge r d) (hm : ∀ x, x ∈ pts (f x)) :
    ∑ x : V d, ((bad f x).card : ℝ) ≤
      (Fintype.card (V d) : ℝ) * ((r:ℝ) * d.choose (r-1) * (2:ℝ)^r) := by
  have b (x : V d) : (bad f x).card ≤
      ∑ y : V d, ∑ e ∈ collide f y, if x ∈ pts e then 1 else 0 := by
    let h (y : V d) := (collide f y).filter fun e => x ∈ pts e
    have sub : bad f x ⊆ Finset.univ.biUnion h := by
      intro e he
      obtain ⟨a,y,_,c⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨c,(Finset.mem_filter.mp a).2⟩⟩
    apply (Finset.card_le_card sub).trans
    apply Finset.card_biUnion_le.trans
    exact le_of_eq (Finset.sum_congr rfl fun y _ => Finset.card_filter _ _)
  have v (e : Edge r d) : (∑ x : V d, if x ∈ pts e then 1 else 0 : ℕ) = 2^r := by
    rw [← Finset.card_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,size_pts]
  have w : ∑ x, (bad f x).card ≤ Fintype.card (V d) * (r * d.choose (r-1) * 2^r) := by
    apply (Finset.sum_le_sum (fun x _ => b x)).trans
    rw [Finset.sum_comm,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.sum_comm]
    simp_rw [v,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (count_collide f y (hm y))
  exact_mod_cast w

end
end Tiling
end

section
namespace Tiling
open scoped Classical
noncomputable section
variable {r d : ℕ}
abbrev Cover (r d : ℕ) := ↥(gkwPartitions 2 d {r} Set.univ)

lemma containing (a : Cover r d) (v : V d) :
    ∃ e : Edge r d, e.val ∈ a.val ∧ v ∈ pts e := by
  have h : v ∈ ⋃₀ a.val := a.property.2.2.symm ▸ Set.mem_univ _
  obtain ⟨B,hb,hv⟩ := Set.mem_sUnion.mp h
  obtain ⟨j,hj,hc⟩ := a.property.1 B hb
  obtain rfl : j = r := hj
  exact ⟨⟨B,hc⟩,hb,(mem_pts _ _).mpr hv⟩

def tile (a : Cover r d) (v : V d) : Edge r d := (containing a v).choose

lemma valid (a : Cover r d) (v : V d) : v ∈ pts (tile a v) :=
  (containing a v).choose_spec.2

lemma tile_set (a : Cover r d) (v : V d) : (tile a v).val ∈ a.val :=
  (containing a v).choose_spec.1

lemma unique_tile (a : Cover r d) (v : V d) {B : Set (V d)} (h : B ∈ a.val)
    (hv : v ∈ B) : (tile a v).val = B := by
  by_contra ne
  exact Set.disjoint_left.mp (a.property.2.1 (tile_set a v) h ne)
    ((mem_pts _ _).mp (valid a v)) hv

lemma recover (a : Cover r d) : a.val = Set.range (fun v => (tile a v).val) := by
  ext B
  constructor
  · intro h
    obtain ⟨_,_,s,x,_,e⟩ := a.property.1 B h
    exact ⟨x,unique_tile a x h (e.symm ▸ face_base x s)⟩
  · rintro ⟨x,rfl⟩
    exact tile_set a x

lemma tile_inj : Function.Injective (tile (r := r) (d := d)) := by
  intro a b eq
  apply Subtype.ext
  rw [recover a,recover b,eq]

def err (r d : ℕ) : ℝ :=
  ((r:ℝ) * d.choose (r-1) * (2:ℝ)^r) / (d.choose r : ℝ)

def grid (k m : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin m, ((1 / (m : ℝ)) * ((j : ℕ) / (m : ℝ)) ^ (k - 1)) *
    Real.log (x + (((j : ℕ) + 1 : ℝ) / (m : ℝ)) ^ ((k - 1) * k))

lemma entropy_estimate (hd : r ≤ d) (hz : 0 < Z r d Set.univ)
    {m : ℕ} (hm : 0 < m) :
    Real.log (Z r d Set.univ) - (2:ℝ)^d / (2:ℝ)^r * Real.log (d.choose r) ≤
      (2:ℝ)^d * grid (2^r) m (err r d) := by
  have eq : Z r d Set.univ = ((Finset.univ : Finset (Cover r d)).card : ℝ) := by
    rw [Z,Finset.card_univ,← Nat.card_eq_fintype_card]
    rfl
  rw [eq] at hz ⊢
  have ne := Finset.card_pos.mp (Nat.cast_pos.mp hz)
  have b := finitePriorityEntropy_bound hm pts tile Finset.univ ne (2^r) (d.choose r)
    (by positivity) (Nat.choose_pos hd) size_pts (degree r)
    (fun a _ => valid a)
    (fun a _ v u h => Subtype.ext (unique_tile a u (tile_set a v) ((mem_pts _ _).mp h)))
    tile_inj.injOn (fun a => bad (tile a))
    ((r:ℝ) * d.choose (r-1) * (2:ℝ)^r)
    (fun _ _ _ => Finset.filter_subset _ _)
    (fun a _ v e he => safe (tile a) (valid a) v e (Finset.mem_filter.mp he).2)
    (fun a _ => cost _ (valid a))
  simpa only [V,GKWPoint,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    grid,err] using b

end
end Tiling
end

section
open Filter Topology Finset
noncomputable section
namespace Tiling

namespace Grid

variable {k : ℕ}

def integrand (k : ℕ) (x : ℝ) := x ^ (k - 1) * Real.log x

def primitive (k : ℕ) (x : ℝ) := x ^ k * (Real.log x - 1 / (k : ℝ)) / k

lemma cont_pow_log {n : ℕ} (h : 0 < n) :
    Continuous (fun x : ℝ => x ^ n * Real.log x) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp only [pow_succ, mul_assoc]
  exact (continuous_id.pow m).mul Real.continuous_mul_log

lemma cont_primitive (hk : 2 ≤ k) : Continuous (primitive k) := by
  unfold primitive
  simp only [mul_sub]
  exact ((cont_pow_log (by omega : 0 < k)).sub
    ((continuous_id.pow k).mul continuous_const)).div_const _

lemma deriv_primitive (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive k) (integrand k x) x := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have h := ((hasDerivAt_pow k x).mul
    ((Real.hasDerivAt_log hx.ne').sub_const (1 / (k : ℝ)))).div_const (k : ℝ)
  unfold primitive integrand
  convert h using 1
  have hp : x ^ k = x ^ (k - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  simp only [hp]
  field_simp
  ring

lemma shift (hk : 2 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    |x ^ (k - 1) * Real.log y - integrand k x| ≤ y - x := by
  unfold integrand
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [zero_pow (by omega : k - 1 ≠ 0)] using hxy.le
  have hl := Real.log_le_sub_one_of_pos (div_pos (h.trans hxy) h)
  rw [Real.log_div (h.trans hxy).ne' h.ne'] at hl
  have hn : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr (Real.log_le_log h hxy.le)
  rw [← mul_sub, abs_of_nonneg (mul_nonneg (pow_nonneg hx _) hn)]
  calc
    _ ≤ x * (Real.log y - Real.log x) :=
      mul_le_mul_of_nonneg_right (pow_le_of_le_one hx (hxy.le.trans hy) (by omega)) hn
    _ ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left hl hx
    _ = _ := by field_simp

lemma local_estimate (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → y - x < δ →
      |(y - x) * x ^ (k - 1) * Real.log y - (primitive k y - primitive k x)| ≤
        (y - x) * ε := by
  have hc : Continuous (integrand k) := cont_pow_log (by omega : 0 < k - 1)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc (0:ℝ) 1) hc.continuousOn) (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), by positivity, ?_⟩
  intro x y hx hxy hy hs
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (primitive k) (integrand k)
    hxy (cont_primitive hk).continuousOn (fun _ ha => deriv_primitive hk (hx.trans_lt ha.1))
  have hu := h x ⟨hx,hxy.le.trans hy⟩ z ⟨hx.trans hz.1.le,hz.2.le.trans hy⟩ (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz.1)]
    linarith [(lt_min_iff.mp hs).1, hz.2])
  rw [Real.dist_eq] at hu
  have hb : |x ^ (k - 1) * Real.log y - integrand k z| ≤ ε := by
    apply (abs_sub_le _ (integrand k x) _).trans
    linarith [shift hk hx hxy hy, (lt_min_iff.mp hs).2]
  rw [← (eq_div_iff (sub_pos.mpr hxy).ne').mp he, mul_comm (integrand k z), mul_assoc,
    ← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
  exact mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hxy.le)

lemma unscaled (hk : 2 ≤ k) :
    Tendsto (fun m : ℕ => ∑ j : Fin m, (1 / (m : ℝ)) * ((j : ℕ) / (m : ℝ)) ^ (k - 1) *
      Real.log (((j : ℕ) + 1 : ℝ) / (m : ℝ))) atTop (𝓝 (primitive k 1 - primitive k 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := local_estimate hk (half_pos hε)
  have hinv : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hinv.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with m hm hm0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  let x (i : ℕ) : ℝ := (i : ℝ) / m
  have he : ∑ i : Fin m, (primitive k (x (i.val + 1)) - primitive k (x i.val)) =
      primitive k 1 - primitive k 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => primitive k (x (i + 1)) - primitive k (x i)),
      sum_range_sub (fun i => primitive k (x i))]
    simp [x, hm'.ne']
  rw [Real.dist_eq, ← he, ← sum_sub_distrib]
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  apply lt_of_le_of_lt (b := ∑ _ : Fin m, 1 / (m : ℝ) * (ε / 2))
  · apply sum_le_sum
    intro i _
    have he' : x (i.val + 1) - x i.val = 1 / (m : ℝ) := by
      simp [x, ← sub_div]
    have hy : x (i.val + 1) ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast i.isLt)
    have hb := h (x i.val) (x (i.val + 1)) (by unfold x; positivity)
      (sub_pos.mp (he' ▸ (by positivity : 0 < 1 / (m : ℝ)))) hy (he'.trans_lt hm)
    rw [he'] at hb
    simpa only [x, Nat.cast_add, Nat.cast_one] using hb
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hm'.ne', one_mul]
    exact half_lt_self hε

end Grid

theorem grid_limit {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun m : ℕ => ∑ j : Fin m, ((1 / (m : ℝ)) * ((j : ℕ) / (m : ℝ)) ^ (k - 1)) *
      Real.log ((((j : ℕ) + 1 : ℝ) / (m : ℝ)) ^ ((k - 1) * k)))
      atTop (𝓝 (-((k:ℝ)-1)/k)) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have h := (Grid.unscaled hk).mul_const (((k - 1) * k : ℕ) : ℝ)
  have he : (Grid.primitive k 1 - Grid.primitive k 0) * (((k - 1) * k : ℕ) : ℝ) =
      -((k:ℝ)-1)/k := by
    simp only [Grid.primitive, Real.log_one, one_pow, Real.log_zero, zero_pow (by omega : k ≠ 0),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Real.log_pow]
  ring

end Tiling
end
end

section
namespace Tiling
open Filter Topology Asymptotics

lemma log_choose_limit (r : ℕ) :
    Tendsto (fun d : ℕ => Real.log (d.choose r) - (r:ℝ) * Real.log d)
      atTop (𝓝 (-Real.log r.factorial)) := by
  have nz : ∀ᶠ d : ℕ in atTop, (d:ℝ)^r / r.factorial ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    positivity
  have a := (isEquivalent_iff_tendsto_one nz).mp (isEquivalent_choose r)
  have b := (a.log (by norm_num)).sub_const (Real.log (r.factorial:ℝ))
  rw [Real.log_one,zero_sub] at b
  apply b.congr'
  filter_upwards [eventually_ge_atTop r,eventually_gt_atTop 0] with d hd hp
  have p : 0 < d.choose r := Nat.choose_pos hd
  simp only [Pi.div_apply]
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_pow]
  ring

lemma err_lim {r : ℕ} (hr : 2 ≤ r) : Tendsto (err r) atTop (𝓝 0) := by
  have den : Tendsto (fun d : ℕ => (d:ℝ)-(r-1:ℕ)) atTop atTop :=
    by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-((r-1:ℕ):ℝ)) (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim := den.const_div_atTop ((r:ℝ)*r*2^r)
  apply lim.congr'
  filter_upwards [eventually_ge_atTop r] with d hd
  have p : (0:ℝ) < d.choose r := by exact_mod_cast Nat.choose_pos hd
  have c : 0 < (d:ℝ)-(r-1:ℕ) := sub_pos.mpr (by exact_mod_cast (show r-1 < d by omega))
  have eq : (d.choose r:ℝ)*r = (d.choose (r-1):ℝ)*((d:ℝ)-(r-1:ℕ)) := by
    rw [← Nat.cast_sub (by omega)]
    norm_cast
    simpa [Nat.sub_add_cancel (show 1 ≤ r by omega),mul_comm] using
      Nat.choose_succ_right_eq d (r-1)
  unfold err
  rw [div_eq_div_iff c.ne' p.ne']
  linear_combination (r:ℝ)*2^r*eq

lemma grid_cont (k m : ℕ) : ContinuousAt (grid k m) 0 := by
  unfold grid
  rw [ContinuousAt]
  apply tendsto_finsetSum
  intro j _
  have hm : 0 < m := Fin.pos j
  change ContinuousAt (fun x : ℝ => ((1 / (m : ℝ)) * ((j : ℕ) / (m : ℝ)) ^ (k - 1)) * Real.log (x + (((j : ℕ) + 1 : ℝ) / (m : ℝ)) ^ ((k - 1) * k))) 0
  apply ContinuousAt.const_mul
  apply ContinuousAt.log (by fun_prop)
  simp only [zero_add]
  positivity

end Tiling
end

section
namespace Tiling
open Filter Topology
variable {r d : ℕ}

lemma lower (hr : 2 ≤ r) (hd : r ≤ d) : 0 < Z r d Set.univ ∧
    (2:ℝ)^(d-r) * (Real.log (d.choose r) - ((2:ℝ)^r-1)) ≤ Real.log (Z r d Set.univ) := by
  have h := lower_aux hd (part_point hr) fun _ a b => part_deriv hr hd a b
  refine ⟨?_,finish_lower hd (part_end hr hd _) h⟩
  unfold flow at h
  rw [sub_self,part_end hr hd] at h
  exact pos_of_mul_pos_right ((Real.exp_pos _).trans_le h) (by positivity)

noncomputable def center (r d : ℕ) : ℝ :=
  (Real.log (Z r d Set.univ) - (2:ℝ)^d / (2:ℝ)^r * Real.log (d.choose r)) / (2:ℝ)^d

lemma center_limit (hr : 2 ≤ r) :
    Tendsto (center r) atTop (𝓝 (-((2:ℝ)^r-1)/(2:ℝ)^r)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop r] with d hd
    apply hb.trans_le
    have h := (lower hr hd).2
    have eq : (2:ℝ)^(d-r) = (2:ℝ)^d / (2:ℝ)^r := by
      rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel hd]
    rw [eq] at h
    unfold center
    rw [le_div_iff₀ (by positivity)]
    simp only [div_eq_mul_inv] at h ⊢
    linarith
  · intro b hb
    have g : Tendsto (fun m => grid (2^r) m 0) atTop (𝓝 (-((2:ℝ)^r-1)/(2:ℝ)^r)) := by
      have hp : 2 ≤ (2:ℕ)^r := by
        exact le_trans (by norm_num : 2 ≤ (2:ℕ)^1) (Nat.pow_le_pow_right (by decide) (by omega))
      simpa only [grid,zero_add,Nat.cast_pow,Nat.cast_ofNat] using grid_limit hp
    obtain ⟨m,hm,lt⟩ := ((eventually_gt_atTop 0).and (g.eventually (gt_mem_nhds hb))).exists
    have lim := (grid_cont (2^r) m).tendsto.comp (err_lim hr)
    filter_upwards [eventually_ge_atTop r,lim.eventually (gt_mem_nhds lt)] with d hd hl
    apply lt_of_le_of_lt _ hl
    unfold center
    rw [div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^d)]
    exact entropy_estimate hd (lower hr hd).1 hm

end Tiling
end
