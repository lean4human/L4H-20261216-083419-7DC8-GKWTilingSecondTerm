import TileCount

section
open scoped Classical
noncomputable section
namespace Tiling

variable {r d : ℕ}

namespace Mixed

abbrev Dir (r d : ℕ) := {I : Finset (Fin d) // I.card ∈ ({0,r} : Set ℕ)}

abbrev Code (r d : ℕ) := GKWPoint 2 d → Option (Dir r d)

def stripe (x : GKWPoint 2 d) (i : Dir r d) : Set (GKWPoint 2 d) :=
  {y | ∀ k, k ∉ i.val → y k = x k}

lemma sameStripe {x y : GKWPoint 2 d} {i : Dir r d} (h : y ∈ stripe x i) :
    stripe y i = stripe x i := by
  ext z
  constructor
  · exact fun hz k hk => (hz k hk).trans (h k hk)
  · exact fun hz k hk => (hz k hk).trans (h k hk).symm

lemma stripe_dir {x : GKWPoint 2 d} {i j : Dir r d}
    (h : stripe x i = stripe x j) : i = j := by
  have sub {I J : Dir r d} (he : stripe x I = stripe x J) : I.val ⊆ J.val := by
    intro k hk
    obtain ⟨a,ha⟩ := exists_ne (x k)
    have hu : Function.update x k a ∈ stripe x I :=
      fun t ht => Function.update_of_ne (show t ≠ k from fun e => ht (e.symm ▸ hk)) _ _
    rw [he] at hu
    by_contra hn
    exact ha (by simpa using hu k hn)
  exact Subtype.ext (Finset.Subset.antisymm (sub h) (sub h.symm))

def Valid (S : Set (GKWPoint 2 d)) (f : Code r d) : Prop :=
  (∀ x, x ∈ S ↔ f x ≠ none) ∧
    ∀ x i, f x = some i → ∀ y ∈ stripe x i, f y = some i

abbrev Labels (r : ℕ) (S : Set (GKWPoint 2 d)) := {f : Code r d // Valid S f}

def blocks (f : Code r d) : Set (Set (GKWPoint 2 d)) :=
  {B | ∃ x i, f x = some i ∧ stripe x i = B}

lemma blocks_valid {S : Set (GKWPoint 2 d)} {f : Code r d} (h : Valid S f) :
    blocks f ∈ gkwPartitions 2 d {0,r} S := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x,i,_,rfl⟩
    exact ⟨i.val.card,i.property,i.val,x,rfl,rfl⟩
  · rintro _ ⟨x,i,hx,rfl⟩ _ ⟨y,j,hy,rfl⟩ hne
    rw [Set.disjoint_left]
    intro z hz hz'
    have he := Option.some.inj ((h.2 x i hx z hz).symm.trans (h.2 y j hy z hz'))
    subst j
    exact hne ((sameStripe hz).symm.trans (sameStripe hz'))
  · ext x
    rw [Set.mem_sUnion, h.1]
    constructor
    · rintro ⟨_,⟨y,i,hy,rfl⟩,hx⟩
      rw [h.2 y i hy x hx]
      simp
    · intro hx
      cases he : f x with
      | none => exact (hx he).elim
      | some i => exact ⟨stripe x i,⟨x,i,he,rfl⟩,fun _ _ => rfl⟩

lemma label_iff {S : Set (GKWPoint 2 d)} {f : Code r d} (h : Valid S f)
    (x : GKWPoint 2 d) (i : Dir r d) :
    f x = some i ↔ stripe x i ∈ blocks f := by
  refine ⟨fun he => ⟨x,i,he,rfl⟩, ?_⟩
  rintro ⟨y,j,hj,he⟩
  have hx : x ∈ stripe y j := by rw [he]; exact fun _ _ => rfl
  have he' := stripe_dir ((sameStripe hx).trans he)
  subst j
  exact h.2 y i hj x hx

lemma blocks_surj {S : Set (GKWPoint 2 d)}
    (P : Set (Set (GKWPoint 2 d))) (hP : P ∈ gkwPartitions 2 d {0,r} S) :
    ∃ f : Code r d, Valid S f ∧ blocks f = P := by
  have hs : ∀ B ∈ P, ∃ x, ∃ i : Dir r d, stripe x i = B := by
    intro B hB
    obtain ⟨t,ht,J,x,hJ,rfl⟩ := hP.1 B hB
    exact ⟨x,⟨J,by rw [hJ]; exact ht⟩,rfl⟩
  have pick (x : GKWPoint 2 d) : ∃ a : Option (Dir r d), ∀ i,
      a = some i ↔ stripe x i ∈ P := by
    by_cases he : ∃ j : Dir r d, stripe x j ∈ P
    · obtain ⟨j,hj⟩ := he
      refine ⟨some j, fun i => ⟨fun h => (Option.some.inj h) ▸ hj, fun hi => ?_⟩⟩
      congr 1
      apply stripe_dir (x := x)
      by_contra hne
      exact Set.disjoint_left.mp (hP.2.1 hj hi hne)
        (show x ∈ stripe x j from fun _ _ => rfl) (fun _ _ => rfl)
    · exact ⟨none,fun i => by simp [show stripe x i ∉ P from fun h => he ⟨i,h⟩]⟩
  choose f hf using pick
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [← hP.2.2, Set.mem_sUnion]
    constructor
    · rintro ⟨B,hB,hx⟩
      obtain ⟨y,i,rfl⟩ := hs B hB
      rw [(hf x i).mpr (by rwa [sameStripe hx])]
      simp
    · intro hx
      cases he : f x with
      | none => exact (hx he).elim
      | some i => exact ⟨_,(hf x i).mp he, fun _ _ => rfl⟩
  · intro x i hi y hy
    exact (hf y i).mpr (by rw [sameStripe hy]; exact (hf x i).mp hi)
  · ext B
    constructor
    · rintro ⟨x,i,hi,rfl⟩
      exact (hf x i).mp hi
    · intro hB
      obtain ⟨x,i,rfl⟩ := hs B hB
      exact ⟨x,i,(hf x i).mpr hB,rfl⟩

lemma bij (r : ℕ) (S : Set (GKWPoint 2 d)) :
    Set.BijOn (blocks (r := r)) {f | Valid S f} (gkwPartitions 2 d {0,r} S) := by
    refine ⟨fun _ h => blocks_valid h, ?_, fun P hp => blocks_surj P hp⟩
    intro f hf g hg he
    funext x
    have e (i : Dir r d) : f x = some i ↔ g x = some i := by
      rw [label_iff hf x i, label_iff hg x i, he]
    cases h : f x with
    | some i => exact ((e i).mp h).symm
    | none =>
      cases h' : g x with
      | none => rfl
      | some i => exact (show none = some i from h.symm.trans ((e i).mpr h'))

open Function

def slice (j : Fin d) (b : Fin 2) (S : Set (GKWPoint 2 d)) : Set (GKWPoint 2 d) :=
  {x | update x j b ∈ S}

/-- Cross-layer labels record the entire free coordinate set at each point. -/
abbrev Shared (r d : ℕ) := Set (GKWPoint 2 d × Dir r d)

def vertical (j : Fin d) (f : Code r d) : Shared r d :=
  {p | j ∈ p.2.val ∧ f p.1 = some p.2}

abbrev Tile (S : Set (GKWPoint 2 d)) (j : Fin d) (A : Shared r d) :=
  {f : Code r d // Valid S f ∧ (∀ x b, f (update x j b) = f x) ∧ vertical j f = A}

variable {S : Set (GKWPoint 2 d)} {A : Shared r d} {j : Fin d}

def cut (f : Labels r S) (j : Fin d) (b : Fin 2) :
    Tile (slice j b S) j (vertical j f.val) := by
  refine ⟨fun x => f.val (update x j b), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun x => f.property.1 _
  · intro x i hx y hy
    apply f.property.2 _ i hx
    intro k hk
    by_cases hj : k = j
    · simp [hj]
    · simpa [hj] using hy k hk
  · intro x t
    simp only [update_idem]
  · apply Set.ext
    rintro ⟨x,i⟩
    change (j ∈ i.val ∧ f.val (update x j b) = some i) ↔ j ∈ i.val ∧ f.val x = some i
    constructor
    · rintro ⟨hj,hx⟩
      refine ⟨hj, f.property.2 _ i hx x ?_⟩
      exact fun k hk => (update_of_ne (show k ≠ j from fun e => hk (e.symm ▸ hj)) _ _).symm
    · rintro ⟨hj,hx⟩
      refine ⟨hj, f.property.2 x i hx _ ?_⟩
      exact fun k hk => update_of_ne (show k ≠ j from fun e => hk (e.symm ▸ hj)) _ _

def splice (g : ∀ b : Fin 2, Tile (slice j b S) j A) :
    {f : Labels r S // vertical j f.val = A} := by
  refine ⟨⟨fun x => (g (x j)).val x, ?_, ?_⟩, ?_⟩
  · intro x
    simpa [slice] using (g (x j)).property.1.1 x
  · intro x i hx y hy
    by_cases hij : j ∈ i.val
    · have h : (x,i) ∈ A := by
        rw [← (g (x j)).property.2.2]
        exact ⟨hij,hx⟩
      have h' : (x,i) ∈ vertical j (g (y j)).val := by rw [(g (y j)).property.2.2]; exact h
      exact (g (y j)).property.1.2 x i h'.2 y hy
    · change (g (y j)).val y = some i
      rw [hy j hij]
      exact (g (x j)).property.1.2 x i hx y hy
  · apply Set.ext
    rintro ⟨x,i⟩
    exact Set.ext_iff.mp (g (x j)).property.2.2 (x,i)

def sliceEquiv (S : Set (GKWPoint 2 d)) (j : Fin d) (A : Shared r d) :
    {f : Labels r S // vertical j f.val = A} ≃ (∀ b : Fin 2, Tile (slice j b S) j A) where
  toFun f b := ⟨(cut f.val j b).val,(cut f.val j b).property.1,
    (cut f.val j b).property.2.1,(cut f.val j b).property.2.2.trans f.property⟩
  invFun := splice
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change f.val.val (update x j (x j)) = f.val.val x
    rw [update_eq_self]
  right_inv g := by
    funext b
    apply Subtype.ext
    funext x
    change (g (update x j b j)).val (update x j b) = (g b).val x
    rw [update_self]
    exact (g b).property.2.1 x b

open Finset

lemma stripe_card (x : GKWPoint 2 d) (i : Dir r d) :
    (stripe x i).toFinset.card = 2 ^ i.val.card := by
  let e : stripe x i ≃ (i.val → Fin 2) :=
    { toFun := fun y k => y.val k.val
      invFun := fun z => ⟨fun k => if hk : k ∈ i.val then z ⟨k,hk⟩ else x k,
        fun k hk => dite_eq_right hk⟩
      left_inv := by
        intro y
        apply Subtype.ext
        funext k
        by_cases hk : k ∈ i.val
        · exact dite_eq_left hk
        · exact (dite_eq_right hk).trans (y.property k hk).symm
      right_inv := by
        intro z
        funext k
        exact dite_eq_left k.property }
  rw [Set.toFinset_card, Fintype.card_congr e]
  simp

lemma stripe_zero (x : GKWPoint 2 d) (i : Dir r d) :
    gkwCube (stripe x i) 0 ↔ i.val.card = 0 := by
  refine ⟨?_, fun h => ⟨i.val,x,h,rfl⟩⟩
  rintro ⟨J,y,hJ,h⟩
  let k : Dir r d := ⟨J, by simp [hJ]⟩
  change stripe x i = stripe y k at h
  have hx : x ∈ stripe y k := by rw [← h]; exact fun _ _ => rfl
  have hi := stripe_dir (h.trans (sameStripe hx).symm)
  rw [hi]
  exact hJ

variable {t u : ℝ}

def mass (t u : ℝ) : Option (Dir r d) → ℝ
  | none => 1
  | some i => (if i.val.card = 0 then t else u) ^ (((2 ^ i.val.card : ℕ) : ℝ)⁻¹)

def total (t u : ℝ) (f : Code r d) := ∏ x, mass t u (f x)

lemma mass_nn (ht : 0 ≤ t) (hu : 0 ≤ u) (i : Option (Dir r d)) : 0 ≤ mass t u i := by
  cases i with
  | none => exact zero_le_one
  | some i => exact Real.rpow_nonneg (by split <;> assumption) _

lemma block_mass (ht : 0 ≤ t) (hu : 0 ≤ u) (f : Labels r S) (B : Set (GKWPoint 2 d))
    (h : B ∈ blocks f.val) :
    (∏ x ∈ B.toFinset, mass t u (f.val x)) = if gkwCube B 0 then t else u := by
  obtain ⟨y,i,hy,rfl⟩ := h
  rw [prod_congr rfl (g := fun _ => mass t u (some i)) (fun x hx =>
    congrArg (mass t u) (f.property.2 y i hy x (Set.mem_toFinset.mp hx))),
    prod_const, stripe_card, mass, stripe_zero]
  have hn : 2 ^ i.val.card ≠ (0:ℕ) := by positivity
  by_cases h0 : i.val.card = 0
  · simp only [ite_eq_left h0]
    exact Real.rpow_inv_natCast_pow ht hn
  · simp only [ite_eq_right h0]
    exact Real.rpow_inv_natCast_pow hu hn

lemma total_blocks (ht : 0 ≤ t) (hu : 0 ≤ u) (f : Labels r S) :
    total t u f.val = ∏ B ∈ (blocks f.val).toFinset, if gkwCube B 0 then t else u := by
  have hp := blocks_valid f.property
  have hd : Set.PairwiseDisjoint (↑(blocks f.val).toFinset : Set (Set (GKWPoint 2 d)))
      (fun B => B.toFinset) := by
    rw [Set.coe_toFinset]
    intro B hB C hC hne
    exact Finset.disjoint_left.mpr fun _ h k => Set.disjoint_left.mp (hp.2.1 hB hC hne)
      (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp k)
  have he : (blocks f.val).toFinset.biUnion (fun B => B.toFinset) = S.toFinset := by
    conv_rhs => rw [← hp.2.2]
    ext x
    simp
  unfold total
  rw [← Finset.prod_subset S.toFinset.subset_univ (by
    intro x _ hx
    have h : f.val x = none := by
      by_contra h
      exact hx (Set.mem_toFinset.mpr ((f.property.1 x).mpr h))
    rw [h, mass]), ← he, prod_biUnion hd]
  exact prod_congr rfl fun B hB => block_mass ht hu f B (Set.mem_toFinset.mp hB)

lemma part_total (ht : 0 ≤ t) (hu : 0 ≤ u) (r : ℕ) (S : Set (GKWPoint 2 d)) :
    part r d t u S = ∑ f : Labels r S, total t u f.val := by
  unfold part
  rw [← sum_set_coe]
  symm
  apply Fintype.sum_equiv (Set.BijOn.equiv _ (bij r S))
  intro f
  exact total_blocks ht hu f

end Mixed
end Tiling
end
end

section
open scoped Classical
noncomputable section
namespace Tiling

variable {r d : ℕ} {t u : ℝ}

namespace Mixed

open Finset Function

lemma total_nonneg (ht : 0 ≤ t) (hu : 0 ≤ u) (f : Code r d) :
    0 ≤ total t u f :=
  prod_nonneg fun _ _ => mass_nn ht hu _

lemma cut_product (ht : 0 ≤ t) (hu : 0 ≤ u)
    {S : Set (GKWPoint 2 d)} (f : Labels r S) (j : Fin d) :
    total t u f.val = ∏ b, Real.sqrt (total t u (cut f j b).val) := by
  let swap (p : Fin 2 × GKWPoint 2 d) := (p.2 j, update p.2 j p.1)
  have hi : Involutive swap := by
    rintro ⟨b,x⟩
    simp [swap, update_eq_self]
  let e : Equiv.Perm (Fin 2 × GKWPoint 2 d) := ⟨swap, swap, hi, hi⟩
  have he : ∏ b, total t u (cut f j b).val = total t u f.val ^ 2 := by
    calc
      _ = ∏ p, mass t u (f.val (e p).2) := by rw [Fintype.prod_prod_type]; rfl
      _ = ∏ p : Fin 2 × GKWPoint 2 d, mass t u (f.val p.2) :=
        Equiv.prod_comp e (fun p => mass t u (f.val p.2))
      _ = _ := by rw [Fintype.prod_prod_type]; simp [total]
  rw [← Real.sqrt_prod univ (fun b _ => total_nonneg ht hu (cut f j b).val),
    he, Real.sqrt_sq (total_nonneg ht hu f.val)]

def layer (t u : ℝ) (S : Set (GKWPoint 2 d)) (j : Fin d) (A : Shared r d) : ℝ :=
  ∑ f : Tile S j A, Real.sqrt (total t u f.val)

lemma layer_sum (ht : 0 ≤ t) (hu : 0 ≤ u) (r : ℕ) (S : Set (GKWPoint 2 d)) (j : Fin d) :
    part r d t u S = ∑ A, ∏ b, layer (r := r) t u (slice j b S) j A := by
  rw [part_total ht hu r, ← Fintype.sum_fiberwise (fun f : Labels r S => vertical j f.val)]
  apply sum_congr rfl
  intro A _
  unfold layer
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (sliceEquiv S j A)
  intro f
  exact cut_product ht hu f.val j

lemma layer_sq (ht : 0 ≤ t) (hu : 0 ≤ u) (r : ℕ) (S : Set (GKWPoint 2 d)) (j : Fin d)
    (b : Fin 2) :
    part r d t u (slice j b S) = ∑ A, layer (r := r) t u (slice j b S) j A ^ 2 := by
  have he (c : Fin 2) : slice j c (slice j b S) = slice j b S := by
    ext x
    simp [slice]
  rw [layer_sum ht hu r _ j]
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Mixed

open Mixed

lemma reflect (ht : 0 ≤ t) (hu : 0 ≤ u) (S : Set (GKWPoint 2 d)) (i : Fin d) :
    part r d t u S ^ 2 ≤ part r d t u {x | Function.update x i 0 ∈ S} *
      part r d t u {x | Function.update x i 1 ∈ S} := by
  change part r d t u S ^ 2 ≤ part r d t u (slice i 0 S) * part r d t u (slice i 1 S)
  rw [layer_sum ht hu r S i, layer_sq ht hu r S i 0, layer_sq ht hu r S i 1]
  simp only [Fin.prod_univ_two]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun A => layer (r := r) t u (slice i 0 S) i A) (fun A => layer t u (slice i 1 S) i A)

end Tiling
end
end

section
namespace Tiling
open scoped Classical
variable {r d : ℕ} {t u : ℝ}
abbrev V (d : ℕ) := GKWPoint 2 d

def face (x : V d) (s : Finset (Fin d)) : Set (V d) :=
  {y | ∀ i, i ∉ s → y i = x i}

lemma face_base (x : V d) (s : Finset (Fin d)) : x ∈ face x s := fun _ _ => rfl

lemma face_injective (x : V d) : Function.Injective (face x) := by
  suffices aux : ∀ s t, face x s = face x t → s ⊆ t by
    exact fun s t h => Finset.Subset.antisymm (aux _ _ h) (aux _ _ h.symm)
  intro s t eq i hi
  by_contra h
  obtain ⟨b,hb⟩ := exists_ne (x i)
  have mem : Function.update x i b ∈ face x s := by
    intro j hj
    exact Function.update_of_ne (show j ≠ i from fun e => hj (e.symm ▸ hi)) _ _
  rw [eq] at mem
  exact hb (by simpa using mem i h)

lemma face_of_mem {x : V d} {B : Set (V d)} (hx : x ∈ B) (h : gkwCube B r) :
    ∃ s : Finset (Fin d), s.card = r ∧ B = face x s := by
  obtain ⟨s,a,c,rfl⟩ := h
  refine ⟨s,c,?_⟩
  ext y
  exact ⟨fun hy i hi => (hy i hi).trans (hx i hi).symm,
    fun hy i hi => (hy i hi).trans (hx i hi)⟩

noncomputable def incident (r : ℕ) (x : V d) :=
  (Finset.univ : Finset (Set (V d))).filter (fun B => x ∈ B ∧ gkwCube B r)

lemma inc_eq (x : V d) :
    incident r x = (Finset.powersetCard r Finset.univ).image (face x) := by
  ext B
  simp only [incident,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
    Finset.mem_powersetCard,Finset.subset_univ]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨s,c,e⟩ := face_of_mem hx h
    exact ⟨s,c,e.symm⟩
  · rintro ⟨s,c,rfl⟩
    exact ⟨face_base x s,s,x,c,rfl⟩

lemma inc_card (r : ℕ) (x : V d) : (incident r x).card = d.choose r := by
  rw [inc_eq,Finset.card_image_of_injective _ (face_injective x),
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

lemma pn (ht : 0 ≤ t) (hu : 0 ≤ u) (S : Set (V d)) : 0 ≤ part r d t u S :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split <;> assumption

lemma spread (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ref : ∀ (S : Set (V d)) (i : Fin d), part r d t u S ^ 2 ≤
      part r d t u {x | Function.update x i 0 ∈ S} *
      part r d t u {x | Function.update x i 1 ∈ S})
    (hp : 0 < part r d t u Set.univ) (x : V d) (s : Finset (Fin d)) :
    (part r d t u ({x}ᶜ) / part r d t u Set.univ) ^ (2 ^ s.card) ≤
      part r d t u (face x s)ᶜ / part r d t u Set.univ := by
  induction s using Finset.induction_on with
  | empty =>
    have h : face x ∅ = {x} := by
      ext y
      simp [face,funext_iff]
    simp [h]
  | @insert i s hi ih =>
    let R (b : Fin 2) := {y : V d | Function.update y i b ∈ (face x s)ᶜ}
    have on : R (x i) = (face x (insert i s))ᶜ := by
      ext y
      simp only [R,Set.mem_ofPred_eq,Set.mem_compl_iff,face,Finset.mem_insert]
      apply not_congr
      constructor
      · intro h j hj
        simpa [not_or.mp hj |>.1] using h j (not_or.mp hj).2
      · intro h j hj
        by_cases e : j = i
        · simp [e]
        · simpa [e] using h j (not_or.mpr ⟨e,hj⟩)
    have off (b : Fin 2) (hb : b ≠ x i) : R b = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y h
      exact hb (by simpa using h i hi)
    have a : part r d t u (face x s)ᶜ ^ 2 ≤
        part r d t u (face x (insert i s))ᶜ * part r d t u Set.univ := by
      have f : part r d t u (face x s)ᶜ ^ 2 ≤ part r d t u (R 0) * part r d t u (R 1) :=
        ref _ i
      by_cases e : x i = 0
      · rw [e] at on
        rwa [on,off 1 (by omega)] at f
      · have b : x i = 1 := by omega
        rw [b] at on
        rwa [on,off 0 (by omega),mul_comm] at f
    rw [Finset.card_insert_of_notMem hi,pow_succ,pow_mul]
    apply (pow_le_pow_left₀ (pow_nonneg (div_nonneg (pn ht hu _) hp.le) _) ih 2).trans
    rw [div_pow,div_le_div_iff₀ (by positivity) hp]
    nlinarith [mul_le_mul_of_nonneg_right a hp.le]

lemma drop_le (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ref : ∀ (S : Set (V d)) (i : Fin d), part r d t u S ^ 2 ≤
      part r d t u {x | Function.update x i 0 ∈ S} *
      part r d t u {x | Function.update x i 1 ∈ S})
    (hp : 0 < part r d t u Set.univ) (x : V d)
    (point : part r d t u Set.univ = t * part r d t u ({x}ᶜ) +
      u * ∑ B ∈ incident r x, part r d t u Bᶜ)
    (norm : t + u * (d.choose r : ℝ) = 1) :
    part r d t u ({x}ᶜ) ≤ part r d t u Set.univ := by
  by_contra! lt
  have e : 1 < part r d t u ({x}ᶜ) / part r d t u Set.univ :=
    (one_lt_div hp).mpr lt
  have m : ∀ B ∈ incident r x, part r d t u ({x}ᶜ) ≤ part r d t u Bᶜ := by
    intro B hb
    obtain ⟨hx,hh⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨s,_,rfl⟩ := face_of_mem hx hh
    apply (div_le_div_iff_of_pos_right hp).mp
    apply le_trans _ (spread ht hu ref hp x s)
    simpa only [pow_one] using pow_le_pow_right₀ e.le
      (show 1 ≤ 2^s.card by exact Nat.one_le_two_pow)
  have l := Finset.sum_le_sum m
  rw [Finset.sum_const,nsmul_eq_mul,inc_card] at l
  have a := mul_le_mul_of_nonneg_left l hu
  have b := congrArg (fun z : ℝ => z * part r d t u ({x}ᶜ)) norm
  nlinarith

end Tiling
end

section
namespace Tiling
open scoped Classical
variable {r d : ℕ}

noncomputable def flow (r d : ℕ) (x : ℝ) :=
  part r d (1-x) (x / (d.choose r : ℝ)) Set.univ

lemma continuous_flow (r d : ℕ) : Continuous (flow r d) := by
  unfold flow part
  apply continuous_finsetSum
  intro P _
  apply continuous_finsetProd
  intro B _
  split <;> fun_prop

lemma singles (x : ℝ) (hx : 0 ≤ x) (ht : x ≤ 1) :
    (1-x) ^ (2^d) ≤ flow r d x := by
  let P : Set (Set (V d)) := Set.range fun v => {v}
  have f (v : V d) : gkwCube {v} 0 := by
    refine ⟨∅,v,rfl,?_⟩
    ext w
    simp [funext_iff]
  have mem : P ∈ gkwPartitions 2 d {0,r} Set.univ := by
    refine ⟨?_,?_,?_⟩
    · rintro B ⟨v,rfl⟩
      exact ⟨0,by simp,f v⟩
    · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ hvw
      exact Set.disjoint_singleton.mpr (fun e => hvw (congrArg _ e))
    · exact Set.eq_univ_of_forall fun v => ⟨{v},⟨v,rfl⟩,rfl⟩
  have count : P.toFinset.card = 2^d := by
    have inj : Function.Injective (fun v : V d => ({v} : Set (V d))) := by
      intro v w eq
      simpa using eq
    rw [← Set.ncard_eq_toFinset_card',Set.ncard_range_of_injective inj]
    simp [V,GKWPoint]
  unfold flow part
  apply le_trans _ (Finset.single_le_sum
    (f := fun Q : Set (Set (V d)) => ∏ B ∈ Q.toFinset,
      if gkwCube B 0 then 1-x else x / (d.choose r : ℝ))
    (fun Q _ => Finset.prod_nonneg fun B _ => by split; linarith; positivity)
    (Set.mem_toFinset.mpr mem))
  apply le_of_eq
  rw [← count,← Finset.prod_const]
  refine Finset.prod_congr (by ext B; simp) fun B hB => ?_
  have m : B ∈ P := by simpa only [Set.mem_toFinset] using hB
  obtain ⟨v,rfl⟩ := m
  simp [f v]

lemma exp_bound {F : ℝ → ℝ} {a : ℝ}
    (c : Continuous F) (h : 1 ≤ F 0)
    (lb : ∀ x : ℝ, 0 < x → x < 1 → ∃ y, HasDerivAt F y x ∧ 0 ≤ y + a * F x) :
    Real.exp (-a) ≤ F 1 := by
  let G (x : ℝ) := F x * Real.exp (a*x)
  have derivG (x : ℝ) (hx : x ∈ interior (Set.Icc (0 : ℝ) 1)) :
      ∃ y, HasDerivAt G y x ∧ 0 ≤ y := by
    rw [interior_Icc] at hx
    obtain ⟨y,dy,b⟩ := lb x hx.1 hx.2
    refine ⟨_,dy.mul ((hasDerivAt_id' x).const_mul a).exp,?_⟩
    nlinarith [mul_nonneg b (Real.exp_pos (a*x)).le]
  have m : MonotoneOn G (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · unfold G
      exact (c.mul (by fun_prop)).continuousOn
    · intro x hx
      obtain ⟨y,dy,_⟩ := derivG x hx
      exact dy.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨y,dy,b⟩ := derivG x hx
      rwa [dy.deriv]
  have l := m (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [G,mul_zero,mul_one,Real.exp_zero] at l
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  exact h.trans l

end Tiling
end

section
namespace Tiling
open scoped Classical
variable {r d : ℕ}

lemma lower_aux (hd : r ≤ d)
    (point : ∀ t u : ℝ, ∀ x : V d, part r d t u Set.univ = t * part r d t u ({x}ᶜ) +
      u * ∑ B ∈ incident r x, part r d t u Bᶜ)
    (diff : ∀ x : ℝ, 0 < x → x < 1 → HasDerivAt (flow r d)
      (((2:ℝ)^d * flow r d x -
        (∑ v : V d, part r d (1-x) (x/(d.choose r:ℝ)) ({v}ᶜ)) *
        (1+((2:ℝ)^r-1)*x)) / ((2:ℝ)^r * x)) x) :
    Real.exp (-((2:ℝ)^d * ((2:ℝ)^r-1) / (2:ℝ)^r)) ≤ flow r d 1 := by
  refine exp_bound (continuous_flow r d) ?_ ?_
  · simpa using (singles (r := r) (d := d) 0 le_rfl zero_le_one)
  intro x hx hx'
  refine ⟨_,diff x hx hx',?_⟩
  have cp : (0:ℝ) < d.choose r := by exact_mod_cast Nat.choose_pos hd
  have nt := sub_nonneg.mpr hx'.le
  have nu := (div_pos hx cp).le
  have pf : 0 < flow r d x := lt_of_lt_of_le (pow_pos (sub_pos.mpr hx') _) (singles x hx.le hx'.le)
  have norm : 1-x+x/(d.choose r:ℝ)*(d.choose r:ℝ) = 1 := by
    rw [div_mul_cancel₀ _ cp.ne']
    ring
  have b (v : V d) : part r d (1-x) (x/(d.choose r:ℝ)) ({v}ᶜ) ≤ flow r d x :=
    drop_le nt nu (reflect nt nu) pf v (point _ _ v) norm
  have a := Finset.sum_le_sum (s := Finset.univ) (fun v _ => b v)
  simp only [Finset.sum_const,Finset.card_univ,V,GKWPoint,Fintype.card_fun,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at a
  have h : 0 ≤ 1+((2:ℝ)^r-1)*x :=
    add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hx.le)
  have c := mul_le_mul_of_nonneg_right a h
  field_simp
  nlinarith only [c]

theorem finish_lower (hd : r ≤ d)
    (e : part r d 0 (1/(d.choose r:ℝ)) Set.univ =
      (1/(d.choose r:ℝ)) ^ (2^(d-r)) * Z r d Set.univ)
    (l : Real.exp (-((2:ℝ)^d * ((2:ℝ)^r-1) / (2:ℝ)^r)) ≤ flow r d 1) :
    (2:ℝ)^(d-r) * (Real.log (d.choose r) - ((2:ℝ)^r-1)) ≤ Real.log (Z r d Set.univ) := by
  have cp : (0:ℝ) < d.choose r := by exact_mod_cast Nat.choose_pos hd
  unfold flow at l
  rw [sub_self,e] at l
  have z : 0 < Z r d Set.univ := pos_of_mul_pos_right
    ((Real.exp_pos _).trans_le l) (by positivity)
  have b := Real.log_le_log (Real.exp_pos _) l
  rw [Real.log_exp,Real.log_mul (by positivity) z.ne',Real.log_pow,one_div,
    Real.log_inv,Nat.cast_pow,Nat.cast_ofNat] at b
  have s : (2:ℝ)^d = (2:ℝ)^(d-r) * (2:ℝ)^r := by rw [← pow_add,Nat.sub_add_cancel hd]
  rw [s,mul_assoc, mul_comm ((2:ℝ)^r),← mul_assoc,mul_div_cancel_right₀ _ (by positivity)] at b
  linarith

end Tiling
end
