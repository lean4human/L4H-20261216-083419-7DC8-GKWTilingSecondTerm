import Target

section
open Finset
open scoped Classical

namespace Tiling.Reveal
variable {M V E : Type} [DecidableEq E]

theorem splitCost (A : Finset M) (f : M → E) (cost : M → ℝ)
    (ha : A.Nonempty)
    (h : ∀ e ∈ A.image f, let T := A.filter (fun a => f a = e)
         (T.card : ℝ) * (Real.log T.card + Real.log (A.image f).card) ≤
           ∑ a ∈ T, cost a) :
    (A.card : ℝ) * Real.log A.card ≤ ∑ a ∈ A, cost a := by
  let S := A.image f
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast (ha.image f).card_pos
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
  let g := fun a => Real.log A.card + 1 - cost a
  have bound (e) (he : e ∈ S) :
      ∑ a ∈ A.filter (fun a => f a = e), g a ≤ (A.card : ℝ) / S.card := by
    let T := A.filter (fun a => f a = e)
    have hT : T.Nonempty := by
      obtain ⟨a, hmem, rfl⟩ := mem_image.mp he
      exact ⟨a, mem_filter.mpr ⟨hmem, rfl⟩⟩
    have ht : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
    have he' : (T.card : ℝ) * (Real.log T.card + Real.log S.card) ≤
        ∑ a ∈ T, cost a := h e he
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < (A.card : ℝ) / S.card / T.card by positivity)
    rw [Real.log_div (by positivity) ht.ne', Real.log_div hA.ne' hp.ne'] at hl
    have hh := mul_le_mul_of_nonneg_left hl ht.le
    rw [mul_sub _ _ 1, mul_div_cancel₀ _ ht.ne'] at hh
    change (∑ a ∈ T, (Real.log A.card + 1 - cost a)) ≤ _
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  have hf : ∀ a ∈ A, f a ∈ S := fun a h => mem_image_of_mem _ h
  have hall := sum_le_sum bound
  rw [sum_fiberwise_of_maps_to hf, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne'] at hall
  simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul] at hall
  linarith

variable [DecidableEq V] [Fintype E] {m : ℕ}

def survives (s : E → Finset V) (f : V → E) (l : V → Fin m) (v : V) :=
  univ.filter (fun e => v ∈ s e ∧ ∀ u ∈ s e, ∀ x ∈ s (f u), l x ≤ l v)

def top (s : E → Finset V) (f : V → E) (l : V → Fin m) (v : V) : Prop :=
  ∀ x ∈ (s (f v)).erase v, l x < l v

noncomputable def gain (s : E → Finset V) (f : V → E) (l : V → Fin m) (D : ℕ) (v : V) :=
  if top s f l v then Real.log (survives s f l v).card - Real.log D else 0

variable (s : E → Finset V) (f : M → V → E)

theorem residualEntropy (l : V → Fin m) (r D : ℕ) (hr : r ≠ 0)
    (hs : ∀ e, (s e).card = r)
    (hd : ∀ v, (univ.filter (fun e => v ∈ s e)).card = D)
    (U : Finset V) (A : Finset M) (ha : A.Nonempty)
    (hm : ∀ a ∈ A, ∀ x ∈ U, x ∈ s (f a x))
    (he : ∀ a ∈ A, ∀ x ∈ U, ∀ y ∈ s (f a x), y ∈ U ∧ f a y = f a x)
    (hi : ∀ a ∈ A, ∀ b ∈ A, (∀ x ∈ U, f a x = f b x) → a = b) :
    (A.card : ℝ) * Real.log A.card ≤
      ∑ a ∈ A, ((U.card : ℝ) / r * Real.log D + ∑ v ∈ U, gain s (f a) l D v) := by
  induction U using Finset.strongInductionOn generalizing A with
  | _ U ih =>
  by_cases hu : U.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hu] at hi ⊢
    obtain ⟨a, h⟩ := ha
    have hA : A = {a} := by
      ext b
      rw [mem_singleton]
      exact ⟨fun hb => hi b hb a h (by simp), by rintro rfl; exact h⟩
    simp [hA]
  obtain ⟨v, hv, hvmax⟩ := exists_max_image U l hu
  let F := fun a => f a v
  apply splitCost A F _ ha
  intro e hmem
  obtain ⟨a₀, ha₀, ha₀e⟩ := mem_image.mp hmem
  change f a₀ v = e at ha₀e
  subst e
  let T := A.filter (fun a => f a v = f a₀ v)
  let E₀ := s (f a₀ v)
  have hve : v ∈ E₀ := hm a₀ ha₀ v hv
  have sub : E₀ ⊆ U := fun x hx => (he a₀ ha₀ v hv x hx).1
  have ss : U \ E₀ ⊂ U :=
    ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hv)).2 hve⟩
  have eqAt (a) (ha : a ∈ T) (x) (hx : x ∈ E₀) : f a x = f a₀ v := by
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    exact (he a ha v hv x (h.symm ▸ hx)).2.trans h
  have hsmall := ih _ ss T ⟨a₀, mem_filter.mpr ⟨ha₀,rfl⟩⟩
    (fun a ha x hx => hm a (mem_filter.mp ha).1 x (mem_sdiff.mp hx).1)
    (by
      intro a hat x hx y hy
      obtain ⟨ha, _⟩ := mem_filter.mp hat
      obtain ⟨hxu, hxe⟩ := mem_sdiff.mp hx
      obtain ⟨hyu, hxy⟩ := he a ha x hxu y hy
      refine ⟨mem_sdiff.mpr ⟨hyu, fun h => hxe ?_⟩, hxy⟩
      have heq := hxy.symm.trans (eqAt a hat y h)
      change x ∈ s (f a₀ v)
      rw [← heq]
      exact hm a ha x hxu)
    (by
      intro a ha b hb hab
      apply hi a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      intro x hx
      by_cases hx' : x ∈ E₀
      · exact (eqAt a ha x hx').trans (eqAt b hb x hx').symm
      · exact hab x (mem_sdiff.mpr ⟨hx,hx'⟩))
  change (T.card : ℝ) * (Real.log T.card + Real.log (A.image F).card) ≤ ∑ a ∈ T, _
  rw [mul_add]
  apply le_trans (add_le_add hsmall (le_refl _))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro a hat
  have hat' := (mem_filter.mp hat).1
  have hcand : A.image F ⊆ survives s (f a) l v := by
    intro b hb
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    refine mem_filter.mpr ⟨mem_univ _, hm b' hb' v hv, ?_⟩
    intro u hu x hx
    exact hvmax x (he a hat' u (he b' hb' v hv u hu).1 x hx).1
  have hdeg : (survives s (f a) l v).card ≤ D := by
    rw [← hd v]
    exact card_le_card (fun b hb => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.1⟩)
  have hlog : Real.log (A.image F).card ≤ Real.log D + gain s (f a) l D v := by
    have hp : 0 < ((A.image F).card : ℝ) := by exact_mod_cast (ha.image F).card_pos
    unfold gain
    split
    · rw [add_sub_cancel]
      exact Real.log_le_log hp (by exact_mod_cast card_le_card hcand)
    · rw [add_zero]
      exact Real.log_le_log hp (by exact_mod_cast (card_le_card hcand).trans hdeg)
  have hz : ∑ x ∈ E₀, gain s (f a) l D x = gain s (f a) l D v := by
    apply sum_eq_single_of_mem v hve
    intro x hx hne
    have ht : ¬ top s (f a) l x := by
      intro ht
      have hh : v ∈ s (f a x) := by rw [eqAt a hat x hx]; exact hve
      exact (not_lt_of_ge (hvmax x (sub hx))) (ht v (mem_erase.mpr ⟨hne.symm, hh⟩))
    simp [gain, ht]
  have hsum := sum_sdiff sub (f := gain s (f a) l D)
  rw [hz] at hsum
  have hcard : ((U \ E₀).card : ℝ) + r = U.card := by
    have hc := card_sdiff_add_card_eq_card sub
    rw [show E₀.card = r from hs _] at hc
    exact_mod_cast hc
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  rw [← hcard, add_div, div_self hr', ← hsum]
  linarith

end Tiling.Reveal
end

section
open Finset
open scoped Classical

namespace Tiling.Reveal

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

def box (v : V) (k : Fin m) (A B : Finset V) :=
  univ.filter (fun l : V → Fin m => l v = k ∧ (∀ x ∈ A, l x < k) ∧ ∀ x ∈ B, l x ≤ k)

noncomputable def mass (k : Fin m) (r : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ((k.val : ℝ) / m)^(r-1)

noncomputable def chance (k : Fin m) (r : ℕ) : ℝ :=
  (((k.val : ℝ) + 1) / m)^((r-1)*r)

theorem count_box (v : V) (k : Fin m) {A B : Finset V} (ha : v ∉ A) (hb : v ∉ B)
    (hd : Disjoint A B) :
    ((box v k A B).card : ℝ) = (Fintype.card (V → Fin m) : ℝ) *
      ((1 / (m : ℝ)) * ((k.val : ℝ) / m)^A.card) *
      (((k.val : ℝ) + 1) / m)^B.card := by
  let R := fun (x : V) => univ.filter (fun t : Fin m =>
    (x = v → t = k) ∧ (x ∈ A → t < k) ∧ (x ∈ B → t ≤ k))
  have he : box v k A B = Fintype.piFinset R := by
    ext l
    simp only [box, R, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hv,h₁,h₂⟩ x
      exact ⟨by rintro rfl; exact hv, h₁ x, h₂ x⟩
    · exact fun h => ⟨(h v).1 rfl, fun x => (h x).2.1, fun x => (h x).2.2⟩
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  have pointwise (x : V) : ((R x).card : ℝ) =
      (m : ℝ) * (if x = v then 1 / (m : ℝ) else 1) *
      (if x ∈ A then (k.val : ℝ) / m else 1) *
      (if x ∈ B then ((k.val : ℝ)+1) / m else 1) := by
    by_cases hv : x = v
    · subst x
      have eq : R v = {k} := by ext; simp [R, ha, hb]
      rw [eq]
      simp [ha,hb,hm]
    by_cases hx : x ∈ A
    · have hn := disjoint_left.mp hd hx
      have eq : R x = Iio k := by ext; simp [R, hv, hx, hn]
      rw [eq]
      simp [hv,hx,hn,mul_div_cancel₀ _ hm,Fin.card_Iio]
    by_cases hy : x ∈ B
    · have eq : R x = Iic k := by ext; simp [R, hv, hx, hy]
      rw [eq]
      simp [hv,hx,hy,mul_div_cancel₀ _ hm,Fin.card_Iic]
    · simp [R,hv,hx,hy]
  rw [he, Fintype.card_piFinset, Nat.cast_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  simp only [pointwise, prod_mul_distrib, prod_const, card_univ, prod_ite_mem,
    univ_inter, prod_ite_eq', mem_univ, ite_true]
  ring

end Tiling.Reveal
end

section
open Finset
open scoped Classical

namespace Tiling.Reveal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {m r D : ℕ} (s : E → Finset V) (f : V → E)
  (hm : ∀ v, v ∈ s (f v)) (he : ∀ v u, u ∈ s (f v) → f u = f v)
  (hs : ∀ e, (s e).card = r)
  (v : V) (k : Fin m)

def wins := box v k ((s (f v)).erase v) ∅

omit [Fintype E] [DecidableEq E] in
theorem mem_wins (l : V → Fin m) :
    l ∈ wins s f v k ↔ l v = k ∧ top s f l v := by
  simp only [wins, box, mem_filter, mem_univ, true_and, notMem_empty, false_implies,
    implies_true, and_true, top]
  exact and_congr_right fun h => by rw [h]

omit [Fintype E] [DecidableEq E] in
include hm hs in
theorem wins_size :
    ((wins s f v k).card : ℝ) = (Fintype.card (V → Fin m) : ℝ) * mass k r := by
  unfold wins
  rw [count_box _ _ (notMem_erase _ _) (notMem_empty _) (disjoint_empty_right _)]
  simp [card_erase_of_mem (hm v), hs, mass]

include hm he hs in
theorem good_bound (e : E) (hv : v ∈ s e)
    (hi : Set.InjOn f (↑((s e).erase v) : Set V))
    (hne : ∀ u ∈ (s e).erase v, f v ≠ f u) :
    (((wins s f v k).filter (fun l => e ∈ survives s f l v)).card : ℝ) ≤
      ((wins s f v k).card : ℝ) * chance k r := by
  let U := (s e).erase v
  let B := U.biUnion (fun u => s (f u))
  have pair : (U : Set V).PairwiseDisjoint (fun u => s (f u)) := by
    intro a ha b hb hab
    exact disjoint_left.mpr fun x hx hy =>
      hab (hi ha hb ((he a x hx).symm.trans (he b x hy)))
  have hc : B.card = (r-1)*r := by
    rw [show B = U.biUnion (fun u => s (f u)) from rfl, card_biUnion pair]
    simp [hs, U, card_erase_of_mem hv]
  have hd : Disjoint (s (f v)) B := by
    apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hb
    exact hne u hu ((he v x hx).symm.trans (he u x hxu))
  have sub : (wins s f v k).filter (fun l => e ∈ survives s f l v) ⊆
      box v k ((s (f v)).erase v) B := by
    intro l hl
    obtain ⟨hl, hsur⟩ := mem_filter.mp hl
    obtain ⟨heq, ht, _⟩ := (mem_filter.mp hl).2
    refine mem_filter.mpr ⟨mem_univ _, heq, ht, ?_⟩
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    rw [← heq]
    simp only [survives, mem_filter, mem_univ, true_and] at hsur
    exact hsur.2 u (mem_erase.mp hu).2 x hxu
  apply le_trans (Nat.cast_le.mpr (card_le_card sub))
  rw [count_box _ _ (notMem_erase _ _) (disjoint_left.mp hd (hm v))
    (hd.mono_left (erase_subset _ _)), wins_size s f hm hs, hc,
    card_erase_of_mem (hm v), hs]
  exact le_rfl

include hm he hs in
theorem mean_count (bad : Finset E) (hd : (univ.filter (fun e => v ∈ s e)).card = D)
    (hg : ∀ e ∈ univ.filter (fun e => v ∈ s e), e ∉ bad →
      Set.InjOn f (↑((s e).erase v) : Set V) ∧ ∀ u ∈ (s e).erase v, f v ≠ f u) :
    (∑ l ∈ wins s f v k, ((survives s f l v).card : ℝ)) ≤
      ((wins s f v k).card : ℝ) * (bad.card + (D : ℝ)*chance k r) := by
  let A := wins s f v k
  let I := univ.filter (fun e => v ∈ s e)
  let C (e : E) := A.filter (fun l => e ∈ survives s f l v)
  let b (e : E) : ℝ := if e ∈ bad then (A.card : ℝ) else 0
  have hswap : (∑ l ∈ A, ((survives s f l v).card : ℝ)) = ∑ e ∈ I, ((C e).card : ℝ) := by
    have hrep (l : V → Fin m) : survives s f l v = I.filter (fun e => e ∈ survives s f l v) := by
      ext e
      simp [I, survives]
    calc
      _ = ∑ l ∈ A, ∑ e ∈ I, if e ∈ survives s f l v then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro l _
        rw [← sum_filter, ← hrep]
        simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        rw [← sum_filter]
        simp [C]
  have hbad : (∑ e ∈ I, b e) ≤ (bad.card : ℝ)*A.card := by
    simp only [b, ← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))
  rw [hswap]
  calc
    _ ≤ ∑ e ∈ I, (b e + (A.card : ℝ) * chance k r) := by
      apply sum_le_sum
      intro e he'
      by_cases hb : e ∈ bad
      · have hle : (C e).card ≤ A.card := card_filter_le _ _
        simp only [b, ite_eq_left hb]
        exact (Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right (by unfold chance; positivity))
      · obtain ⟨h₁,h₂⟩ := hg e he' hb
        simp only [b, ite_eq_right hb, zero_add]
        exact good_bound s f hm he hs v k e (mem_filter.mp he').2 h₁ h₂
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, show I.card = D from hd]
      change _ ≤ (A.card : ℝ) * _
      linarith

end Tiling.Reveal
end

section
open Finset
open scoped Classical

namespace Tiling.Reveal

theorem log_average {α : Type} (A : Finset α) (x : α → ℝ) (b : ℝ)
    (hx : ∀ a ∈ A, 0 < x a) (h : ∑ a ∈ A, x a ≤ A.card * b) :
    ∑ a ∈ A, Real.log (x a) ≤ A.card * Real.log b := by
  by_cases he : A.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp he]
  have hb : 0 < b := pos_of_mul_pos_right ((sum_pos hx he).trans_le h) (by positivity)
  have ht (a) (ha : a ∈ A) : b * Real.log (x a) ≤ x a + b * Real.log b - b := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (hx a ha) hb)
    rw [Real.log_div (hx a ha).ne' hb.ne'] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hb.le
    rw [mul_sub _ _ 1, mul_div_cancel₀ _ hb.ne'] at hh'
    linarith
  have hall := sum_le_sum ht
  rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← mul_sum] at hall
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {m r D : ℕ} (s : E → Finset V) (f : V → E)
  (hm : ∀ v, v ∈ s (f v)) (he : ∀ v u, u ∈ s (f v) → f u = f v)
  (hs : ∀ e, (s e).card = r)
  (v : V) (bad : Finset E) (hd : (univ.filter (fun e => v ∈ s e)).card = D)
  (hg : ∀ e ∈ univ.filter (fun e => v ∈ s e), e ∉ bad →
      Set.InjOn f (↑((s e).erase v) : Set V) ∧ ∀ u ∈ (s e).erase v, f v ≠ f u)

include hm he hs hd hg in
theorem at_level (k : Fin m) (hD : 0 < D) :
    (∑ l ∈ wins s f v k, gain s f l D v) ≤
      (Fintype.card (V → Fin m) : ℝ) *
       (mass k r * Real.log ((bad.card : ℝ)/D + chance k r)) := by
  have hp : 0 < (D : ℝ) := by exact_mod_cast hD
  let x (l : V → Fin m) := ((survives s f l v).card : ℝ) / D
  have hpos (l) (hl : l ∈ wins s f v k) : 0 < ((survives s f l v).card : ℝ) := by
    have ht := ((mem_wins s f v k l).mp hl).2
    apply Nat.cast_pos.mpr
    apply card_pos.mpr
    refine ⟨f v, ?_⟩
    simp only [survives, mem_filter, mem_univ, true_and]
    refine ⟨hm v, ?_⟩
    intro u hu y hy
    rw [he v u hu] at hy
    by_cases hy' : y = v
    · rw [hy']
    · exact (ht y (mem_erase.mpr ⟨hy',hy⟩)).le
  have hn (l) (hl : l ∈ wins s f v k) : gain s f l D v = Real.log (x l) := by
    rw [gain, ite_eq_left ((mem_wins s f v k l).mp hl).2]
    exact (Real.log_div (hpos l hl).ne' hp.ne').symm
  rw [sum_congr rfl hn, ← mul_assoc, ← wins_size s f hm hs v k]
  apply log_average _ _ _ (fun l hl => div_pos (hpos l hl) hp)
  rw [← sum_div]
  apply le_trans (div_le_div_of_nonneg_right (mean_count s f hm he hs v k bad hd hg) hp.le)
  apply le_of_eq
  rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ hp.ne']

include hm he hs hd hg in
theorem at_vertex (hD : 0 < D) :
    (∑ l : V → Fin m, gain s f l D v) ≤
      (Fintype.card (V → Fin m) : ℝ) *
       ∑ k : Fin m, mass k r * Real.log ((bad.card : ℝ)/D + chance k r) := by
  have eq : (∑ l : V → Fin m, gain s f l D v) =
      ∑ k : Fin m, ∑ l ∈ wins s f v k, gain s f l D v := by
    let U := univ.filter (fun l : V → Fin m => top s f l v)
    have hall : (∑ l : V → Fin m, gain s f l D v) = ∑ l ∈ U, gain s f l D v := by
      symm
      apply sum_subset (filter_subset _ _)
      intro l _ hl
      have ht : ¬top s f l v := fun h => hl (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp [gain,ht]
    rw [hall, ← sum_fiberwise_of_maps_to (t := univ)
      (show ∀ l ∈ U, l v ∈ (univ : Finset (Fin m)) from fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro k _
    have hset : U.filter (fun l => l v = k) = wins s f v k := by
      ext l
      simp [mem_wins, U, and_comm]
    rw [hset]
  rw [eq, mul_sum]
  exact sum_le_sum fun k _ => at_level s f hm he hs v bad hd hg k hD

end Tiling.Reveal
end

section
open Finset
open scoped Classical

namespace Tiling
open Reveal

variable {V E M : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private theorem one_matching {m r D : ℕ} (hm : 0 < m) (hD : 0 < D)
    (s : E → Finset V) (f : V → E) (bad : V → Finset E) (B : ℝ)
    (hs : ∀ e, (s e).card = r)
    (hd : ∀ v, (univ.filter (fun e => v ∈ s e)).card = D)
    (hf : ∀ v, v ∈ s (f v))
    (he : ∀ v u, u ∈ s (f v) → f u = f v)
    (hg : ∀ v, ∀ e ∈ univ.filter (fun e => v ∈ s e), e ∉ bad v →
      Set.InjOn f (↑((s e).erase v) : Set V) ∧ ∀ u ∈ (s e).erase v, f v ≠ f u)
    (hb : ∑ v, ((bad v).card : ℝ) ≤ (Fintype.card V : ℝ) * B) :
    (∑ l : V → Fin m, ∑ v, gain s f l D v) ≤
      (Fintype.card (V → Fin m) : ℝ) * ((Fintype.card V : ℝ) *
        ∑ k : Fin m, mass k r * Real.log (B / D + chance k r)) := by
  have hk (k : Fin m) :
      ∑ v, Real.log (((bad v).card : ℝ) / D + chance k r) ≤
        (Fintype.card V : ℝ) * Real.log (B / D + chance k r) := by
    rw [← card_univ]
    apply log_average
    · intro v _
      unfold chance
      positivity
    · rw [sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul, card_univ,
        mul_add, ← mul_div_assoc]
      exact add_le_add (div_le_div_of_nonneg_right hb (by positivity)) (le_refl _)
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := univ) (fun v _ =>
    at_vertex (m := m) s f hf he hs v (bad v) (hd v) (hg v) hD))
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hk k) (by unfold mass; positivity)

theorem finitePriorityEntropy_bound {m : ℕ} (hm : 0 < m)
    (s : E → Finset V) (f : M → V → E)
    (A : Finset M) (ha : A.Nonempty)
    (r D : ℕ) (hr : r ≠ 0) (hD : 0 < D)
    (hs : ∀ e, (s e).card = r)
    (hd : ∀ v, (univ.filter (fun e => v ∈ s e)).card = D)
    (hf : ∀ a ∈ A, ∀ v, v ∈ s (f a v))
    (he : ∀ a ∈ A, ∀ v u, u ∈ s (f a v) → f a u = f a v)
    (hi : Set.InjOn f (↑A : Set M))
    (bad : M → V → Finset E) (B : ℝ)
    (_hb : ∀ a ∈ A, ∀ v, bad a v ⊆ univ.filter (fun e => v ∈ s e))
    (hg : ∀ a ∈ A, ∀ v, ∀ e ∈ univ.filter (fun e => v ∈ s e), e ∉ bad a v →
      Set.InjOn (f a) (↑((s e).erase v) : Set V) ∧ ∀ u ∈ (s e).erase v, f a v ≠ f a u)
    (hB : ∀ a ∈ A, ∑ v, ((bad a v).card : ℝ) ≤ (Fintype.card V : ℝ) * B) :
    Real.log A.card - (Fintype.card V : ℝ) / r * Real.log D ≤
      (Fintype.card V : ℝ) * ∑ k : Fin m,
        ((1 / (m : ℝ)) * ((k.val : ℝ) / m) ^ (r - 1)) *
          Real.log (B / D + (((k.val : ℝ) + 1) / m) ^ ((r - 1) * r)) := by
  let N : ℝ := Fintype.card V
  let H := N / r * Real.log D
  let C := N * ∑ k : Fin m, mass k r * Real.log (B / D + chance k r)
  let L : ℝ := Fintype.card (V → Fin m)
  have hp : 0 < L := by
    dsimp [L]
    rw [Fintype.card_fun, Fintype.card_fin]
    positivity
  have ha' : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
  have lower (l : V → Fin m) :
      (A.card : ℝ) * (Real.log A.card - H) ≤ ∑ a ∈ A, ∑ v, gain s (f a) l D v := by
    have h := residualEntropy s f l r D hr hs hd univ A ha
      (fun a h v _ => hf a h v)
      (fun a h v _ u hu => ⟨mem_univ _, he a h v u hu⟩)
      (fun a h b h' h₀ => hi h h' (funext fun v => h₀ v (mem_univ _)))
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ] at h
    rw [mul_sub, sub_le_iff_le_add, add_comm]
    exact h
  have hh := sum_le_sum (s := univ) (fun l _ => lower l)
  rw [sum_const, nsmul_eq_mul, card_univ, sum_comm] at hh
  have hu := sum_le_sum (s := A) (fun a h =>
    one_matching hm hD s (f a) (bad a) B hs hd (hf a h) (he a h) (hg a h) (hB a h))
  rw [sum_const, nsmul_eq_mul] at hu
  change Real.log A.card - H ≤ C
  apply (mul_le_mul_iff_right₀ hp).mp
  apply (mul_le_mul_iff_right₀ ha').mp
  rw [mul_left_comm]
  exact hh.trans hu

end Tiling
end
