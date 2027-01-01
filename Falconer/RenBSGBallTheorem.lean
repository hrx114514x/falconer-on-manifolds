import Falconer.RenBSGCoverComparability
import Falconer.RenBSGDiscreteTheorem

/-! Minimal finite closed-ball covering numbers and their comparison to
the actual occupied-cell representation; product graph comparison uses
the product max metric on two Euclidean factors. -/
open Set Metric Finset
namespace Falconer
noncomputable section

def renBSGFiniteBallCover {X : Type*} [PseudoMetricSpace X] (δ : ℝ)
    (A : Set X) (C : Finset X) : Prop :=
  ∀ x ∈ A, ∃ c ∈ C, dist x c ≤ δ

def renBSGBallNum {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (A : Set X) : ℕ :=
  sInf {n | ∃ C : Finset X, renBSGFiniteBallCover δ A C ∧ C.card = n}

theorem renBSGBallNum_le {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (A : Set X)
    (C : Finset X) (hC : renBSGFiniteBallCover δ A C) :
    renBSGBallNum δ A ≤ C.card :=
  Nat.sInf_le ⟨C,hC,rfl⟩

theorem renBSGBallNum_attained {X : Type*} [PseudoMetricSpace X] (δ : ℝ)
    (A : Set X) (h : ∃ C : Finset X, renBSGFiniteBallCover δ A C) :
    ∃ C : Finset X, renBSGFiniteBallCover δ A C ∧ C.card = renBSGBallNum δ A := by
  obtain ⟨C,hC⟩ := h
  exact Nat.sInf_mem (show {n | ∃ C : Finset X, renBSGFiniteBallCover δ A C ∧ C.card = n}.Nonempty
    from ⟨C.card,C,hC,rfl⟩)

theorem renBSG_euc_occupied_of_cover {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (C : Finset (EuclideanSpace ℝ (Fin d)))
    (hC : renBSGFiniteBallCover δ A C) :
    ∃ P : Finset (Fin d → ℤ), ∀ a, a ∈ P ↔
      ∃ x ∈ A, renBSGAddr δ (fun i => x i) = a := by
  classical
  let D := C.image fun x i => x i
  let P := (renBSGBallAddressCover δ D).filter fun a =>
    ∃ x ∈ A, renBSGAddr δ (fun i => x i) = a
  refine ⟨P,?_⟩
  intro a
  constructor
  · exact fun ha => (mem_filter.mp ha).2
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨c,hc,hd⟩ := hC x hx
    exact mem_filter.mpr ⟨renBSGBallAddressCover_mem hδ D _ ⟨fun i => c i,
      mem_image.mpr ⟨c,hc,rfl⟩,renBSGEuc_dist_coord x c hd⟩,⟨x,hx,rfl⟩⟩

theorem renBSG_euc_ball_num_compare {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (P : Finset (Fin d → ℤ))
    (hP : ∀ a, a ∈ P ↔ ∃ x ∈ A, renBSGAddr δ (fun i => x i) = a) :
    renBSGBallNum δ A ≤ P.card*(d+1)^d ∧
      P.card ≤ renBSGBallNum δ A*3^d := by
  obtain ⟨C,hC,hcover⟩ := renBSGAddr_eucBall_centers hδ A P
    (fun x hx => (hP _).mpr ⟨x,hx,rfl⟩)
  obtain ⟨C',hC',hcard⟩ := renBSGBallNum_attained δ A ⟨C,hcover⟩
  exact ⟨(renBSGBallNum_le δ A C hcover).trans hC,by
    rw [← hcard]
    exact renBSGAddr_eucBall_cover hδ A C' hC' P (fun a ha => (hP a).mp ha)⟩

/-- A cell-pair graph, all endpoints supplied as Euclidean vectors. -/
def renBSGEucPairGraph {d : ℕ} (δ : ℝ)
    (P : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (E : Finset ((Fin d → ℤ) × (Fin d → ℤ))) : Prop :=
  ∀ a, a ∈ E ↔ ∃ p ∈ P,
      (renBSGAddr δ (fun i => p.1 i), renBSGAddr δ (fun i => p.2 i)) = a

/-- From finitely many occupied Euclidean cell pairs, construct a genuine
cover with product balls, and conversely pay only 3^(2d) cells per ball. -/
theorem renBSG_euc_pair_ball_num_compare {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (P : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (E : Finset ((Fin d → ℤ) × (Fin d → ℤ))) (hE : renBSGEucPairGraph δ P E) :
    renBSGBallNum δ P ≤ E.card*((d+1)^d)^2 ∧
      E.card ≤ renBSGBallNum δ P*(3^d)^2 := by
  classical
  let cell (a : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | renBSGAddr δ (fun i => x i) = a}
  have hcover (a : Fin d → ℤ) := renBSGAddr_eucBall_centers hδ (cell a)
      ({a}:Finset (Fin d → ℤ)) (by
        intro x hx
        exact mem_singleton.mpr hx)
  choose C hcard hc using hcover
  let cover := E.biUnion fun a => (C a.1).product (C a.2)
  have hcvo : renBSGFiniteBallCover δ P cover := by
    intro p hp
    let a := (renBSGAddr δ (fun i => p.1 i),renBSGAddr δ (fun i => p.2 i))
    have ha : a ∈ E := (hE _).mpr ⟨p,hp,rfl⟩
    obtain ⟨x,hx,hxd⟩ := hc a.1 p.1 rfl
    obtain ⟨y,hy,hyd⟩ := hc a.2 p.2 rfl
    exact ⟨(x,y),mem_biUnion.mpr ⟨a,ha,mem_product.mpr ⟨hx,hy⟩⟩,by
      change max (dist p.1 x) (dist p.2 y) ≤ δ
      exact max_le hxd hyd⟩
  have hcvcard : cover.card ≤ E.card*((d+1)^d)^2 := by
    calc
      _ ≤ ∑ a ∈ E, ((C a.1).product (C a.2)).card := card_biUnion_le
      _ ≤ ∑ _ ∈ E, ((d+1)^d)^2 := by
        apply sum_le_sum
        intro a ha
        rw [show ((C a.1).product (C a.2)).card = (C a.1).card * (C a.2).card from Finset.card_product _ _,pow_two]
        exact Nat.mul_le_mul (by simpa using hcard a.1) (by simpa using hcard a.2)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨C',hC',hC'card⟩ := renBSGBallNum_attained δ P ⟨cover,hcvo⟩
  let near := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
    (renBSGNeighbors (renBSGAddr δ (fun i => p.1 i))).product
      (renBSGNeighbors (renBSGAddr δ (fun i => p.2 i)))
  have hsub : E ⊆ C'.biUnion near := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := (hE _).mp ha
    obtain ⟨c,hc,hd⟩ := hC' p hp
    change max (dist p.1 c.1) (dist p.2 c.2) ≤ δ at hd
    obtain ⟨h1,h2⟩ := max_le_iff.mp hd
    exact mem_biUnion.mpr ⟨c,hc,mem_product.mpr ⟨
      renBSGAddr_neighbors hδ _ _ (renBSGEuc_dist_coord p.1 c.1 h1),
      renBSGAddr_neighbors hδ _ _ (renBSGEuc_dist_coord p.2 c.2 h2)⟩⟩
  refine ⟨(renBSGBallNum_le δ P cover hcvo).trans hcvcard,?_⟩
  rw [← hC'card]
  calc
    _ ≤ (C'.biUnion near).card := card_le_card hsub
    _ ≤ ∑ p ∈ C', (near p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ C', (3^d)^2 := by
      apply sum_le_sum
      intro p hp
      dsimp [near]
      rw [Finset.card_product,pow_two]
      exact Nat.mul_le_mul (renBSGNeighbors_card _) (renBSGNeighbors_card _)
    _ = _ := by simp [Nat.mul_comm]

def renBSGToEuc {d : ℕ} : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm

def renBSGRealBallNum {d : ℕ} (δ : ℝ) (A : Set (Fin d → ℝ)) : ℕ :=
  renBSGBallNum δ (renBSGToEuc '' A)

def renBSGRealPairNum {d : ℕ} (δ : ℝ)
    (A B : Set (Fin d → ℝ)) (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop) : ℕ :=
  renBSGBallNum δ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
    ∃ x ∈ A, ∃ y ∈ B, R x y ∧ renBSGToEuc x = p.1 ∧ renBSGToEuc y = p.2}

theorem renBSG_real_ball_num_compare {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (Fin d → ℝ)) (P : Finset (Fin d → ℤ))
    (hP : renBSGAddr δ '' A = (P : Set (Fin d → ℤ))) :
    renBSGRealBallNum δ A ≤ P.card*(d+1)^d ∧
      P.card ≤ renBSGRealBallNum δ A*3^d := by
  apply renBSG_euc_ball_num_compare hδ _ P
  intro a
  rw [← Finset.mem_coe,← hP]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨renBSGToEuc x,⟨x,hx,rfl⟩,he⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact ⟨x,hx,he⟩

theorem renBSG_real_pair_num_compare {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A B : Set (Fin d → ℝ)) (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (P Q : Finset (Fin d → ℤ))
    (hP : renBSGAddr δ '' A = (P : Set (Fin d → ℤ)))
    (hQ : renBSGAddr δ '' B = (Q : Set (Fin d → ℤ))) :
    renBSGRealPairNum δ A B R ≤ (renBSGCellGraph δ A B R P Q).card*((d+1)^d)^2 ∧
      (renBSGCellGraph δ A B R P Q).card ≤ renBSGRealPairNum δ A B R*(3^d)^2 := by
  apply renBSG_euc_pair_ball_num_compare hδ
  intro a
  rw [renBSGCellGraph_mem]
  constructor
  · rintro ⟨_,x,hx,y,hy,hr,hxa,hya⟩
    exact ⟨(renBSGToEuc x,renBSGToEuc y),⟨x,hx,y,hy,hr,rfl,rfl⟩,Prod.ext hxa hya⟩
  · rintro ⟨p,⟨x,hx,y,hy,hr,hp1,hp2⟩,he⟩
    rw [← hp1,← hp2] at he
    obtain ⟨hxa,hya⟩ := Prod.mk.inj he
    refine ⟨⟨?_,?_⟩,x,hx,y,hy,hr,hxa,hya⟩
    · rw [← Finset.mem_coe,← hP]; exact ⟨x,hx,hxa⟩
    · rw [← Finset.mem_coe,← hQ]; exact ⟨y,hy,hya⟩

/-- Discretized BSG in Euclidean closed-ball cover numbers, using the
max-metric product graph. All finite address sets are exact original
occupied cells. Constants are deliberately explicit in dimension. -/
theorem renBSG_euc_ball_theorem {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A B : Set (Fin d → ℝ)) (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (P Q S : Finset (Fin d → ℤ))
    (hP : renBSGAddr δ '' A = (P : Set (Fin d → ℤ)))
    (hQ : renBSGAddr δ '' B = (Q : Set (Fin d → ℤ)))
    (hS : renBSGAddr δ '' {z | ∃ x ∈ A, ∃ y ∈ B, R x y ∧ x+y=z} =
        (S : Set (Fin d → ℤ)))
    {K : ℝ} (hK : 1 ≤ K)
    (hedge : (renBSGRealBallNum δ A:ℝ)*renBSGRealBallNum δ B/K ≤
      renBSGRealPairNum δ A B R)
    (hsmall : (renBSGRealBallNum δ {z | ∃ x ∈ A, ∃ y ∈ B, R x y ∧ x+y=z}:ℝ) ≤
      K*Real.sqrt ((renBSGRealBallNum δ A:ℝ)*renBSGRealBallNum δ B)) :
    let c : ℝ := (d+1:ℝ)^d * (3:ℝ)^d
    let K' := (2:ℝ)^d*(c^2*K)
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (renBSGRealBallNum δ A:ℝ)/(16*K'^2*c) ≤ renBSGRealBallNum δ A' ∧
      (renBSGRealBallNum δ B:ℝ)/(16*K'^2*c) ≤ renBSGRealBallNum δ B' ∧
      (renBSGRealBallNum δ A:ℝ)*renBSGRealBallNum δ B/(16*K'^2*c^2) ≤
        renBSGRealPairNum δ A' B' R ∧
      (renBSGRealBallNum δ {z | ∃ x ∈ A', ∃ y ∈ B', x+y=z}:ℝ) ≤
        c*(2:ℝ)^d*4096*K'^8*Real.sqrt ((renBSGRealBallNum δ A:ℝ)*renBSGRealBallNum δ B) := by
  classical
  let D : ℝ := (d+1:ℝ)^d
  let L : ℝ := (3:ℝ)^d
  let c := D*L
  let K₀ := c^2*K
  let K' := (2:ℝ)^d*K₀
  let a : ℝ := renBSGRealBallNum δ A
  let b : ℝ := renBSGRealBallNum δ B
  let p : ℝ := P.card
  let q : ℝ := Q.card
  have hD : 1 ≤ D := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ c := by dsimp [c]; nlinarith
  have hK₀ : 1 ≤ K₀ := by dsimp [K₀]; nlinarith
  have hd0 : 0 < D := by linarith
  have hl0 : 0 < L := by linarith
  have hk0 : 0 < K := by linarith
  have hk' : 0 < K' := by dsimp [K',K₀]; positivity
  have ha : a ≤ p*D := by dsimp [a,p,D]; exact_mod_cast (renBSG_real_ball_num_compare hδ A P hP).1
  have hb : b ≤ q*D := by dsimp [b,q,D]; exact_mod_cast (renBSG_real_ball_num_compare hδ B Q hQ).1
  have hp : p ≤ a*L := by dsimp [a,p,L]; exact_mod_cast (renBSG_real_ball_num_compare hδ A P hP).2
  have hq : q ≤ b*L := by dsimp [b,q,L]; exact_mod_cast (renBSG_real_ball_num_compare hδ B Q hQ).2
  have hgraph : (renBSGRealPairNum δ A B R:ℝ) ≤
      (renBSGCellGraph δ A B R P Q).card*D^2 := by
    dsimp [D]; exact_mod_cast (renBSG_real_pair_num_compare hδ A B R P Q hP hQ).1
  have hPQ : p*q ≤ a*b*L^2 := by
    calc
      _ ≤ (a*L)*(b*L) := mul_le_mul hp hq (by dsimp [q]; positivity) (by dsimp [a]; positivity)
      _ = _ := by ring
  have hab : a*b ≤ p*q*D^2 := by
    calc
      _ ≤ (p*D)*(q*D) := mul_le_mul ha hb (by dsimp [b]; positivity) (by dsimp [p]; positivity)
      _ = _ := by ring
  have heg : p*q/K₀ ≤ (renBSGCellGraph δ A B R P Q).card := by
    apply (div_le_iff₀ (by dsimp [K₀]; positivity : 0 < K₀)).mpr
    have hh : a*b ≤ ((renBSGCellGraph δ A B R P Q).card:ℝ)*D^2*K :=
      (div_le_iff₀ hk0).mp (hedge.trans hgraph)
    dsimp [K₀,c]
    calc
      _ ≤ a*b*L^2 := hPQ
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hh (sq_nonneg L)
        convert h using 1 <;> ring
  have hScomp : (S.card:ℝ) ≤
      (renBSGRealBallNum δ {z | ∃ x ∈ A, ∃ y ∈ B, R x y ∧ x+y=z}:ℝ)*L := by
    dsimp [L]; exact_mod_cast (renBSG_real_ball_num_compare hδ _ S hS).2
  have hsq : Real.sqrt (a*b) ≤ Real.sqrt (p*q)*D := by
    have h := Real.sqrt_le_sqrt hab
    rw [Real.sqrt_mul (show 0 ≤ p*q by dsimp [p,q]; positivity),Real.sqrt_sq hd0.le] at h
    exact h
  have hSsmall : (S.card:ℝ) ≤ K₀*Real.sqrt (p*q) := by
    calc
      _ ≤ K*Real.sqrt (a*b)*L := hScomp.trans (mul_le_mul_of_nonneg_right hsmall hl0.le)
      _ ≤ K*(Real.sqrt (p*q)*D)*L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hk0.le) hl0.le
      _ = c*K*Real.sqrt (p*q) := by dsimp [c]; ring
      _ ≤ _ := by dsimp [K₀]; nlinarith [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg (zero_le_one.trans hc) (mul_nonneg hk0.le (Real.sqrt_nonneg (p*q))))]
  obtain ⟨P',hPP,Q',hQQ,hp',hq',hPI,hQI,hE',S',hS',hSI⟩ :=
    renBSG_discrete_occupied δ A B R P Q S hP hQ hK₀ heg hSsmall
      (fun x hx y hy hr => by rw [← Finset.mem_coe,← hS]; exact ⟨_,⟨x,hx,y,hy,hr,rfl⟩,rfl⟩)
  let A' := renBSGLift δ A P'
  let B' := renBSGLift δ B Q'
  have hp'upper : (P'.card:ℝ) ≤ (renBSGRealBallNum δ A':ℝ)*L := by
    dsimp [L]; exact_mod_cast (renBSG_real_ball_num_compare hδ A' P' hPI).2
  have hq'upper : (Q'.card:ℝ) ≤ (renBSGRealBallNum δ B':ℝ)*L := by
    dsimp [L]; exact_mod_cast (renBSG_real_ball_num_compare hδ B' Q' hQI).2
  have he'upper : ((renBSGCellGraph δ A' B' R P' Q').card:ℝ) ≤
      (renBSGRealPairNum δ A' B' R:ℝ)*L^2 := by
    dsimp [L]; exact_mod_cast (renBSG_real_pair_num_compare hδ A' B' R P' Q' hPI hQI).2
  have hSide (x y z : ℝ) (hx : x ≤ y*D) (hy : y/(16*K'^2) ≤ z*L) :
      x/(16*K'^2*c) ≤ z := by
    apply (div_le_iff₀ (by dsimp [c]; positivity : 0 < 16*K'^2*c)).mpr
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < 16*K'^2)).mp hy) hd0.le
    exact hx.trans (by dsimp [c]; convert h using 1 <;> ring)
  change ∃ A' ⊆ A, ∃ B' ⊆ B, a/(16*K'^2*c) ≤ (renBSGRealBallNum δ A':ℝ) ∧ b/(16*K'^2*c) ≤ (renBSGRealBallNum δ B':ℝ) ∧ a*b/(16*K'^2*c^2) ≤ (renBSGRealPairNum δ A' B' R:ℝ) ∧ (renBSGRealBallNum δ {z | ∃ x ∈ A', ∃ y ∈ B', x+y=z}:ℝ) ≤ c*(2:ℝ)^d*4096*K'^8*Real.sqrt (a*b)
  refine ⟨A',renBSGLift_subset δ A P',B',renBSGLift_subset δ B Q',
    hSide a p _ ha (hp'.trans hp'upper),hSide b q _ hb (hq'.trans hq'upper),?_,?_⟩
  · have h := (div_le_iff₀ (by positivity : 0 < 16*K'^2)).mp (hE'.trans he'upper)
    apply (div_le_iff₀ (by positivity : 0 < 16*K'^2*c^2)).mpr
    exact hab.trans (by
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg D)
      dsimp [c]; convert h' using 1 <;> ring)
  · have hSI' : renBSGAddr δ '' {z | ∃ x ∈ A', ∃ y ∈ B', x+y=z} = (S':Set (Fin d → ℤ)) := by
      rw [hSI]
      ext z
      simp only [Set.mem_image,Set.mem_setOf_eq]
      constructor
      · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,hz⟩; exact ⟨x,hx,y,hy,hz⟩
      · rintro ⟨x,hx,y,hy,hz⟩; exact ⟨x+y,⟨x,hx,y,hy,rfl⟩,hz⟩
    have hS'comp : (renBSGRealBallNum δ {z | ∃ x ∈ A', ∃ y ∈ B', x+y=z}:ℝ) ≤ (S'.card:ℝ)*D := by
      dsimp [D]; exact_mod_cast (renBSG_real_ball_num_compare hδ _ S' hSI').1
    have hsq' : Real.sqrt (p*q) ≤ Real.sqrt (a*b)*L := by
      have h := Real.sqrt_le_sqrt hPQ
      rw [Real.sqrt_mul (show 0 ≤ a*b by dsimp [a,b]; positivity),Real.sqrt_sq hl0.le] at h
      exact h
    calc
      _ ≤ ((2:ℝ)^d*4096*K'^8*Real.sqrt (p*q))*D :=
        hS'comp.trans (mul_le_mul_of_nonneg_right hS' hd0.le)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq' (by positivity : 0 ≤ (2:ℝ)^d*4096*K'^8)) hd0.le
        dsimp [c]; convert h using 1 <;> ring

end
end Falconer
