import Target

namespace Tiling
noncomputable def Z (r d : ℕ) (S : Set (GKWPoint 2 d)) : ℝ :=
  (gkwPartitions 2 d {r} S).ncard

end Tiling

section
namespace Tiling
open scoped Classical
noncomputable def part (r d : ℕ) (t u : ℝ) (S : Set (GKWPoint 2 d)) : ℝ :=
  ∑ P ∈ (gkwPartitions 2 d {0,r} S).toFinset,
    ∏ B ∈ P.toFinset, if gkwCube B 0 then t else u
end Tiling
end

section
namespace Tiling
open scoped Classical
variable {q d r : ℕ}

theorem size_of_face {B : Set (GKWPoint q d)} (h : gkwCube B r) :
    B.ncard = q ^ r ∧ r ≤ d := by
  obtain ⟨S,a,rfl,rfl⟩ := h
  let e : (S → Fin q) → GKWPoint q d := fun u i => if hi : i ∈ S then u ⟨i,hi⟩ else a i
  have inj : Function.Injective e := by
    intro u v eq
    funext i
    simpa [e,i.property] using congrFun eq i.val
  have ran : {x : GKWPoint q d | ∀ i, i ∉ S → x i = a i} = Set.range e := by
    ext x
    constructor
    · intro hx
      refine ⟨fun i => x i.val,?_⟩
      funext i
      dsimp [e]
      split
      · rfl
      · exact (hx i ‹_›).symm
    · rintro ⟨u,rfl⟩ i hi
      simp [e,hi]
  rw [ran,Set.ncard_range_of_injective inj]
  simp
  simpa using Finset.card_le_univ S

end Tiling
end

section
namespace Tiling
noncomputable section
open scoped Classical

variable {r d : ℕ}

def packWeight (t u : ℝ) (P : Set (Set (GKWPoint 2 d))) : ℝ :=
  ∏ B ∈ P.toFinset, if gkwCube B 0 then t else u

def packFull (r d : ℕ) := (gkwPartitions 2 d {0,r} Set.univ).toFinset

theorem pack_unit (x : GKWPoint 2 d) : gkwCube {x} 0 := by
  refine ⟨∅, x, rfl, ?_⟩
  ext y
  simp [funext_iff]

theorem pack_unit_eq {B : Set (GKWPoint 2 d)} {x : GKWPoint 2 d}
    (hB : gkwCube B 0) (hx : x ∈ B) : B = {x} := by
  obtain ⟨S, a, hs, rfl⟩ := hB
  obtain rfl := Finset.card_eq_zero.mp hs
  have he : x = a := funext fun i => hx i (by simp)
  subst a
  ext y
  simp [funext_iff]

theorem pack_ne_unit (hr : 2 ≤ r) {B : Set (GKWPoint 2 d)}
    (h : gkwCube B r) : ¬gkwCube B 0 := by
  intro h0
  have eq := (size_of_face h).1.symm.trans (size_of_face h0).1
  exact (show 1 < 2 ^ r from one_lt_pow₀ (by decide : (1 : ℕ) < 2)
    (show r ≠ 0 by omega)).ne' (by simpa using eq)

private theorem pack_trim {P : Set (Set (GKWPoint 2 d))}
    (hp : P ∈ gkwPartitions 2 d {0,r} Set.univ)
    {B : Set (GKWPoint 2 d)} (hb : B ∈ P) :
    P \ {B} ∈ gkwPartitions 2 d {0,r} Bᶜ := by
  refine ⟨fun A h => hp.1 A h.1, hp.2.1.mono Set.sdiff_subset, ?_⟩
  ext x
  constructor
  · rintro ⟨A, ⟨hA, hn⟩, hx⟩
    exact fun hx' => Set.disjoint_left.mp (hp.2.1 hA hb hn) hx hx'
  · intro hn
    have hx : x ∈ ⋃₀ P := by rw [hp.2.2]; trivial
    obtain ⟨A, ha, hx⟩ := hx
    exact ⟨A, ⟨ha, fun he => hn ((Set.mem_singleton_iff.mp he) ▸ hx)⟩, hx⟩

private theorem pack_not_mem {B : Set (GKWPoint 2 d)} (hne : B.Nonempty)
    {P : Set (Set (GKWPoint 2 d))} (hp : P ∈ gkwPartitions 2 d {0,r} Bᶜ) : B ∉ P := by
  obtain ⟨x,hx⟩ := hne
  intro hb
  have hm : x ∈ ⋃₀ P := ⟨B,hb,hx⟩
  rw [hp.2.2] at hm
  exact hm hx

theorem pack_remove (r : ℕ) (t u : ℝ) {B : Set (GKWPoint 2 d)} (hne : B.Nonempty)
    (hb : ∃ k ∈ ({0,r} : Set ℕ), gkwCube B k) :
    ∑ P ∈ (packFull r d).filter (fun P => B ∈ P), packWeight t u P =
      (if gkwCube B 0 then t else u) * part r d t u Bᶜ := by
  unfold part
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun P _ => insert B P) (fun P _ => P \ {B}) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    have hp := Set.mem_toFinset.mp hP
    refine Finset.mem_filter.mpr ⟨?_, Set.mem_insert _ _⟩
    change insert B P ∈ (gkwPartitions 2 d {0,r} Set.univ).toFinset
    refine Set.mem_toFinset.mpr (show insert B P ∈ gkwPartitions 2 d {0,r} Set.univ from
      ⟨?_, ?_, ?_⟩)
    · rintro A (rfl | ha)
      · exact hb
      · exact hp.1 A ha
    · have dis : ∀ A ∈ P, Disjoint B A := by
        intro A ha
        apply Set.disjoint_left.mpr
        intro x hx hy
        have he : x ∈ ⋃₀ P := ⟨A,ha,hy⟩
        rw [hp.2.2] at he
        exact he hx
      rintro A (rfl | ha) C (rfl | hc) hn
      · exact (hn rfl).elim
      · exact dis _ hc
      · exact (dis _ ha).symm
      · exact hp.2.1 ha hc hn
    · rw [Set.sUnion_insert, hp.2.2, Set.union_compl_self]
  · intro P hP
    obtain ⟨hp, hb'⟩ := Finset.mem_filter.mp hP
    exact Set.mem_toFinset.mpr (pack_trim (Set.mem_toFinset.mp hp) hb')
  · intro P hP
    have hn := pack_not_mem hne (Set.mem_toFinset.mp hP)
    ext A
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  · intro P hP
    have hm := (Finset.mem_filter.mp hP).2
    ext A
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    grind
  · intro P hP
    have hn := pack_not_mem hne (Set.mem_toFinset.mp hP)
    unfold packWeight
    let w := fun A : Set (GKWPoint 2 d) => if gkwCube A 0 then t else u
    trans ∏ A ∈ insert B P.toFinset, w A
    · rw [Finset.prod_insert (by simpa using hn)]
    · exact Finset.prod_congr (by ext; simp) (fun _ _ => rfl)

theorem pack_remove_one (r : ℕ) (t u : ℝ) (x : GKWPoint 2 d) :
    ∑ P ∈ (packFull r d).filter (fun P => {x} ∈ P), packWeight t u P =
      t * part r d t u ({x}ᶜ) := by
  rw [pack_remove r t u (Set.singleton_nonempty _) ⟨0, by simp, pack_unit x⟩,
    ite_eq_left (pack_unit x)]

theorem part_point {r d : ℕ} (hr : 2 ≤ r) (t u : ℝ) (x : GKWPoint 2 d) :
    part r d t u Set.univ = t * part r d t u ({x}ᶜ) +
      u * ∑ B ∈ (Finset.univ : Finset (Set (GKWPoint 2 d))).filter
        (fun B => x ∈ B ∧ gkwCube B r), part r d t u Bᶜ := by
  let E := (Finset.univ : Finset (Set (GKWPoint 2 d))).filter (fun B => x ∈ B ∧ gkwCube B r)
  have he : u * ∑ B ∈ E, part r d t u Bᶜ =
      ∑ B ∈ E, ∑ P ∈ (packFull r d).filter (fun P => B ∈ P), packWeight t u P := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B hb
    obtain ⟨hx, hc⟩ := (Finset.mem_filter.mp hb).2
    rw [pack_remove r t u ⟨x, hx⟩ ⟨r, by simp, hc⟩, ite_eq_right (pack_ne_unit hr hc)]
  rw [he, ← pack_remove_one]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  change ∑ P ∈ packFull r d, packWeight t u P = _
  apply Finset.sum_congr rfl
  intro P hP
  have hp : P ∈ gkwPartitions 2 d {0,r} Set.univ := Set.mem_toFinset.mp hP
  have hx : x ∈ ⋃₀ P := by rw [hp.2.2]; trivial
  obtain ⟨B,hb,hx⟩ := hx
  have unique (A) (ha : A ∈ P) (hy : x ∈ A) : A = B :=
    Classical.byContradiction fun h => Set.disjoint_left.mp (hp.2.1 ha hb h) hy hx
  obtain ⟨j,hj,hc⟩ := hp.1 B hb
  rcases hj with rfl | hj
  · have eb := pack_unit_eq hc hx
    subst B
    rw [ite_eq_left hb, Finset.sum_eq_zero, add_zero]
    intro A ha
    obtain ⟨hy, ha'⟩ := (Finset.mem_filter.mp ha).2
    refine ite_eq_right fun hm => pack_ne_unit hr ha' ?_
    rw [unique A hm hy]
    exact pack_unit x
  · have ej : j = r := hj
    subst j
    have notone : {x} ∉ P := fun h =>
      pack_ne_unit hr hc ((unique _ h rfl) ▸ pack_unit x)
    rw [ite_eq_right notone, zero_add, Finset.sum_eq_single_of_mem B
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hc⟩), ite_eq_left hb]
    intro A ha hn
    exact ite_eq_right fun hm => hn (unique _ hm (Finset.mem_filter.mp ha).2.1)

end
end Tiling
end

section
namespace Tiling
noncomputable section
open scoped Classical

variable {r d : ℕ}

private theorem pack_union_size {α : Type} [Finite α] (T : Finset (Set α))
    (h : (T : Set (Set α)).Pairwise Disjoint) :
    (⋃₀ (T : Set (Set α))).ncard = ∑ B ∈ T, B.ncard := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert B T hb ih =>
    rw [Finset.coe_insert] at h
    have hd : Disjoint B (⋃₀ (T : Set (Set α))) := by
      apply Set.disjoint_left.mpr
      rintro x hx ⟨A, hA, ha⟩
      have hne : B ≠ A := by rintro rfl; exact hb hA
      exact Set.disjoint_left.mp (h (Set.mem_insert B _) (Set.mem_insert_of_mem _ hA) hne) hx ha
    rw [Finset.coe_insert, Set.sUnion_insert, Set.ncard_union_eq hd,
      Finset.sum_insert hb, ih (h.mono (Set.subset_insert _ _))]

theorem pack_sum_size {D : Set ℕ} {P : Set (Set (GKWPoint 2 d))}
    (hp : P ∈ gkwPartitions 2 d D Set.univ) :
    ∑ B ∈ P.toFinset, B.ncard = 2^d := by
  have h : (P.toFinset : Set _) = P := Set.coe_toFinset _
  rw [← pack_union_size P.toFinset (by rw [h]; exact hp.2.1), h, hp.2.2]
  simp [GKWPoint, Nat.card_eq_fintype_card]

private theorem pure_weight {P : Set (Set (GKWPoint 2 d))}
    (hr : 2 ≤ r) (hd : r ≤ d) (u : ℝ) (hp : P ∈ gkwPartitions 2 d {r} Set.univ) :
    packWeight 0 u P = u ^ (2^(d-r)) := by
  have h : ∀ B ∈ P.toFinset, gkwCube B r := by
    intro B hb
    obtain ⟨a, ha, h'⟩ := hp.1 B (Set.mem_toFinset.mp hb)
    rwa [Set.mem_singleton_iff.mp ha] at h'
  have hc : P.toFinset.card = 2^(d-r) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^r by positivity)
    calc
      _ = ∑ _ ∈ P.toFinset, 2^r := by simp
      _ = ∑ B ∈ P.toFinset, B.ncard :=
        Finset.sum_congr rfl fun B hb => (size_of_face (h B hb)).1.symm
      _ = _ := by rw [pack_sum_size hp, ← pow_add, Nat.sub_add_cancel hd]
  unfold packWeight
  rw [Finset.prod_congr rfl (g := fun _ => u)
    (fun B hb => ite_eq_right (pack_ne_unit hr (h B hb))), Finset.prod_const, hc]

theorem part_end {r d : ℕ} (hr : 2 ≤ r) (hd : r ≤ d) (u : ℝ) :
    part r d 0 u Set.univ = u ^ (2^(d-r)) * Z r d Set.univ := by
  let E := (gkwPartitions 2 d {r} Set.univ).toFinset
  have sub : E ⊆ packFull r d := by
    intro P hP
    have hp := Set.mem_toFinset.mp hP
    refine Set.mem_toFinset.mpr ⟨?_, hp.2⟩
    intro B hb
    obtain ⟨a, ha, h⟩ := hp.1 B hb
    exact ⟨a, Or.inr ha, h⟩
  change ∑ P ∈ packFull r d, packWeight 0 u P = _
  rw [← Finset.sum_subset sub]
  · rw [Finset.sum_congr rfl (g := fun _ => u ^ (2^(d-r)))
      (fun _ hp => pure_weight hr hd u (Set.mem_toFinset.mp hp)), Finset.sum_const,
      nsmul_eq_mul, mul_comm]
    unfold Z
    rw [Set.ncard_eq_toFinset_card']
  · intro P hP hn
    have hp := Set.mem_toFinset.mp hP
    have ex : ∃ B ∈ P, gkwCube B 0 := by
      by_contra! he
      apply hn
      refine Set.mem_toFinset.mpr ⟨?_, hp.2⟩
      intro B hb
      obtain ⟨a, ha, h⟩ := hp.1 B hb
      rcases ha with rfl | ha
      · exact (he B hb h).elim
      · exact ⟨a, ha, h⟩
    obtain ⟨B, hb, hc⟩ := ex
    exact Finset.prod_eq_zero (Set.mem_toFinset.mpr hb) (ite_eq_left hc)

end
end Tiling
end

section
namespace Tiling
noncomputable section
open scoped Classical

variable {r d : ℕ}

private theorem marked_points (P : Set (Set (GKWPoint 2 d))) :
    ∑ B ∈ P.toFinset, (if gkwCube B 0 then (1:ℝ) else 0) =
      ∑ x : GKWPoint 2 d, if {x} ∈ P then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ => {x}) ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Finset.mem_filter.mp hx).2, pack_unit x⟩
  · intro x _ y _ he
    simpa using he
  · intro B hB
    obtain ⟨hb, h0⟩ := Finset.mem_filter.mp hB
    obtain ⟨S, a, _, he⟩ := id h0
    have ha : a ∈ B := by rw [he]; exact fun _ _ => rfl
    have eq := pack_unit_eq h0 ha
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eq.symm⟩
    rw [← eq]
    exact Set.mem_toFinset.mp hb

private theorem prod_log_deriv {α : Type} (s : Finset α) (f : α → ℝ → ℝ) (c : α → ℝ)
    (θ : ℝ) (h : ∀ a ∈ s, HasDerivAt (f a) (c a * f a θ) θ) :
    HasDerivAt (fun t => ∏ a ∈ s, f a t) ((∑ a ∈ s, c a) * ∏ a ∈ s, f a θ) θ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const θ (1 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    have h' := (h a (Finset.mem_insert_self _ _)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    convert h' using 1
    ring

private def packed (r d : ℕ) (P : Set (Set (GKWPoint 2 d))) (t : ℝ) :=
  packWeight (1-t) (t/(d.choose r : ℝ)) P

private theorem packed_deriv (_hr : 2 ≤ r) {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1)
    {P : Set (Set (GKWPoint 2 d))} (hp : P ∈ packFull r d) :
    HasDerivAt (packed r d P)
      (((2:ℝ)^d * packed r d P θ -
        (∑ x : GKWPoint 2 d, if {x} ∈ P then packed r d P θ else 0) *
        ((1+((2:ℝ)^r-1)*θ)/(1-θ))) / ((2:ℝ)^r * θ)) θ := by
  let f : Set (GKWPoint 2 d) → ℝ → ℝ :=
    fun B t => if gkwCube B 0 then 1-t else t/(d.choose r : ℝ)
  let C := (1+((2:ℝ)^r-1)*θ)/(1-θ)
  let c : Set (GKWPoint 2 d) → ℝ := fun B =>
    ((B.ncard : ℝ) - (if gkwCube B 0 then 1 else 0)*C) / ((2:ℝ)^r*θ)
  have hP : P ∈ gkwPartitions 2 d {0,r} Set.univ := Set.mem_toFinset.mp hp
  have step : ∀ B ∈ P.toFinset, HasDerivAt (f B) (c B * f B θ) θ := by
    intro B hb
    by_cases h0 : gkwCube B 0
    · simp only [f, c, h0, ite_true, (size_of_face h0).1, pow_zero, Nat.cast_one, one_mul, C]
      convert (hasDerivAt_id' θ).const_sub (1:ℝ) using 1
      have hne := sub_pos.mpr ht'
      field_simp
      ring
    · obtain ⟨j,hj,h⟩ := hP.1 B (Set.mem_toFinset.mp hb)
      have ej : j = r := Or.resolve_left hj (fun he => h0 (he ▸ h))
      subst j
      simp only [f, c, h0, ite_false, (size_of_face h).1, Nat.cast_pow, Nat.cast_ofNat,
        zero_mul, sub_zero]
      convert (hasDerivAt_id' θ).div_const (d.choose r : ℝ) using 1
      rw [div_eq_mul_inv θ, div_eq_mul_inv (1:ℝ), ← mul_assoc]
      field_simp
  have sz : ∑ B ∈ P.toFinset, (B.ncard : ℝ) = 2^d := by
    exact_mod_cast pack_sum_size hP
  have hs := prod_log_deriv P.toFinset f c θ step
  change HasDerivAt (packed r d P) ((∑ B ∈ P.toFinset, c B) * packed r d P θ) θ at hs
  convert hs using 1
  unfold c
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sz, ← Finset.sum_mul, marked_points]
  have hm : (∑ x : GKWPoint 2 d, if {x} ∈ P then packed r d P θ else 0) =
      (∑ x : GKWPoint 2 d, if {x} ∈ P then (1:ℝ) else 0) * packed r d P θ := by
    rw [Finset.sum_mul]
    simp [ite_mul]
  rw [hm]
  unfold C
  ring

theorem part_deriv {r d : ℕ} (hr : 2 ≤ r) (_hd : r ≤ d)
    {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1) :
    HasDerivAt (fun t : ℝ => part r d (1-t) (t/(d.choose r:ℝ)) Set.univ)
      (((2:ℝ)^d * part r d (1-θ) (θ/(d.choose r:ℝ)) Set.univ -
        (∑ x : GKWPoint 2 d, part r d (1-θ) (θ/(d.choose r:ℝ)) ({x}ᶜ)) *
          (1+((2:ℝ)^r-1)*θ)) / ((2:ℝ)^r*θ)) θ := by
  have hm :
      (∑ P ∈ packFull r d, ∑ x : GKWPoint 2 d, if {x} ∈ P then packed r d P θ else 0) =
      (1-θ) * ∑ x : GKWPoint 2 d, part r d (1-θ) (θ/(d.choose r:ℝ)) ({x}ᶜ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    exact pack_remove_one r _ _ x
  have hs := HasDerivAt.fun_sum (u := packFull r d)
    (fun P hp => packed_deriv hr ht ht' hp)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hm] at hs
  have he : (∑ P ∈ packFull r d, packed r d P θ) =
      part r d (1-θ) (θ/(d.choose r:ℝ)) Set.univ := rfl
  rw [he] at hs
  convert hs using 1
  · rfl
  · have hne := sub_pos.mpr ht'
    field_simp


end
end Tiling
end
