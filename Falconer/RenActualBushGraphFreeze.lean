import Falconer.RenBushRelabel
import Falconer.RenActualBushGramBridge

/-! Actual translated integer-cell graph freeze. The Hilbert lift of
the occupied addresses preserves all incidence-graph cuts; the frozen
tuple is pulled back via the exact mesh address map. -/
open Set MeasureTheory Finset Metric
open scoped ENNReal RealInnerProductSpace BigOperators
namespace Falconer
noncomputable section
open Classical
variable {d m : ℕ}

def renBushPhysicalAddr (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (δ : ℝ) (p : RenKakeyaSpace d) : Fin d → ℤ :=
  renBushAddress o δ (fun i => b.repr p i)

theorem renBushPhysicalAddr_center (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) (z : Fin d → ℤ) :
    renBushPhysicalAddr b o δ (renBushPhysicalCenter b o δ z) = z := by
  funext i
  unfold renBushPhysicalAddr renBushAddress renBushPhysicalCenter
  dsimp only
  rw [renGraphLift_coord]
  have he : (RenGraphNetTube.gridPoint o δ z i-o i)/δ = (z i:ℝ) := by
    unfold RenGraphNetTube.gridPoint
    field_simp [hδ.ne']
  rw [he,Int.floor_intCast]

def renBushPhysicalEmbedding (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) : (Fin d → ℤ) ↪ RenKakeyaSpace d :=
  ⟨renBushPhysicalCenter b o δ,Function.LeftInverse.injective
    (fun z => renBushPhysicalAddr_center b o hδ z)⟩

/-- Transport the original exact plate count to the physical center
image, with no cardinal distortion. -/
theorem renBushPlateBand_map (f : (Fin d → ℤ) ↪ RenKakeyaSpace d)
    (P : Finset (Fin d → ℤ)) (p : Fin d → ℤ) (r : ℝ)
    (V : Submodule ℝ (RenKakeyaSpace d)) :
    renBushPlateBand (P.map f) (f p) r V =
      (P.filter (fun q => ∃ u ∈ V, ‖f q-f p-u‖ < r)).map f := by
  unfold renBushPlateBand
  rw [Finset.filter_map]
  rfl

/-- Exact arbitrary translated graph-form Ren freeze and Kakeya
count. All finite point and tube labels are those of the original
incidence relation G. In particular plate count uses P′, not all P.
The only external analytic premise is the deep multilinear CV bound. -/
theorem renBushGraphKakeya_actual_freeze
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (S : Finset (RenGraphNetTube d))
    (G : Finset ((Fin d → ℤ) × RenGraphNetTube d))
    (Far : (Fin d → ℤ) → (Fin d → ℤ) → Prop) [DecidableRel Far]
    (hP : P.Nonempty)
    {δ C ρ B D M : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hB0 : 0 ≤ B) (hD : 0 < D) (hm : 2 ≤ m) (hd : 0 < d)
    (hdim : m-1 ≤ Module.finrank ℝ (RenKakeyaSpace d))
    (hB : ∀ p ∈ renBushCenters P S (fun p t => (p,t)∈G),
      B ≤ ((renBushFarUnion (renBushPcut P S (fun p t => (p,t)∈G))
        ((renBushTcut P S (fun p t => (p,t)∈G)).filter (fun t => (p,t)∈G))
        (fun p t => (p,t)∈G) (Far p)).card:ℝ))
    (hplate : ∀ p ∈ renBushCenters P S (fun p t => (p,t)∈G),
      ∀ V : Submodule ℝ (RenKakeyaSpace d), Module.finrank ℝ V = m-1 →
      (((renBushPcut P S (fun p t => (p,t)∈G)).filter (fun q =>
        ∃ u ∈ V, ‖renBushPhysicalCenter b o δ q-renBushPhysicalCenter b o δ p-u‖ < ρ)).card:ℝ) ≤ B/2)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖renBushPhysicalCenter b o δ q-renBushPhysicalCenter b o δ p‖ ≤ D)
    (hHit : ∀ p ∈ P, ∀ t ∈ S, (p,t)∈G →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hDegree : ∀ p ∈ P, ((RenGraphNetTube.pointBush S G p).card:ℝ) ≤ M)
    (hsmall : (m.factorial:ℝ)*(m:ℝ)*(2*(8*(d:ℝ)*C*δ/ρ)) ≤ (ρ/D)^(2*m)/2)
    (K : ℝ≥0∞) (hCV : renCarberyValdimarssonBound d m K) :
    ∃ q : Fin m → Fin d → ℤ, (∀ i,q i ∈ P) ∧
    ∃ V : Finset (Fin d → ℤ), V ⊆ renBushCenters P S (fun p t => (p,t)∈G) ∧
      ((renBushCenters P S (fun p t => (p,t)∈G)).card:ℝ)*(B/2)^m ≤
        (V.card:ℝ)*(P.card:ℝ)^m ∧
      (V.card:ℝ≥0∞)*(ENNReal.ofReal ((ρ/D)^m/2))^(renKakeyaExponent m) ≤
        K*ENNReal.ofReal (2*(d:ℝ)*(C+1))^d*(ENNReal.ofReal M^(renKakeyaExponent m))^m := by
  classical
  let f := renBushPhysicalEmbedding b o hδ
  let addr := renBushPhysicalAddr b o δ
  have hinv (p : Fin d → ℤ) : addr (f p) = p := renBushPhysicalAddr_center b o hδ p
  let P' := P.map f
  let R := fun p t => (p,t)∈G
  let R' := fun p t => (addr p,t)∈G
  let Far' := fun p q => Far (addr p) (addr q)
  have hR (p t) : R' (f p) t ↔ R p t := by simp [R',R,hinv]
  have hFar (p q) : Far' (f p) (f q) ↔ Far p q := by simp [Far',hinv]
  have hP' : P'.Nonempty := hP.map
  have hCenters : renBushCenters P' S R' = (renBushCenters P S R).map f :=
    renBushRelabel_centers f P S R R' hR
  have hPcut : renBushPcut P' S R' = (renBushPcut P S R).map f :=
    renBushRelabel_Pcut f P S R R' hR
  have hCenterInv (p : RenKakeyaSpace d) (hp : p ∈ P') : addr p ∈ P ∧ f (addr p) = p := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hp
    simp [hinv,hz]
  have hB' : ∀ p ∈ renBushCenters P' S R',
      B ≤ ((renBushActualNeighbors P' S R' Far' p).card:ℝ) := by
    intro p hp
    rw [hCenters] at hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hp
    rw [renBushRelabel_farUnion f P S R R' hR Far Far' hFar,Finset.card_map]
    exact hB z hz
  have hplate' : ∀ p ∈ renBushCenters P' S R', ∀ V : Submodule ℝ (RenKakeyaSpace d),
      Module.finrank ℝ V = m-1 → ((renBushPlateBand (renBushPcut P' S R') p ρ V).card:ℝ) ≤ B/2 := by
    intro p hp V hV
    rw [hCenters] at hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hp
    rw [hPcut,renBushPlateBand_map f,Finset.card_map]
    exact hplate z hz V hV
  obtain ⟨q',hq',hcount,hvalid⟩ := renBushActual_freeze P' S R' Far' hP' ρ B hB0 m (by omega)
    hdim hB' hplate'
  let q := fun i => addr (q' i)
  have hq (i) : q i ∈ P := (hCenterInv _ (hq' i)).1
  have hqEq (i) : f (q i) = q' i := (hCenterInv _ (hq' i)).2
  let V' := renBushFrozenBase P' S R' Far' ρ q'
  let V := V'.image addr
  have hV' : V' ⊆ P' := fun p hp =>
    renBushPcut_subset P' S R' (renBushCenters_subset P' S R' (hvalid p hp).1)
  have hinj : Set.InjOn addr (↑V' : Set (RenKakeyaSpace d)) := by
    intro p hp q hq he
    exact ((hCenterInv _ (hV' hp)).2.symm.trans (congrArg f he)).trans (hCenterInv _ (hV' hq)).2
  have hcard : V.card = V'.card := Finset.card_image_of_injOn hinj
  have hV : V ⊆ renBushCenters P S R := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have hp' := (hvalid p hp).1
    rw [hCenters] at hp'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hp'
    simpa [hinv] using hx
  have hVP : V ⊆ P := hV.trans ((renBushCenters_subset P S R).trans (renBushPcut_subset P S R))
  refine ⟨q,hq,V,hV,?_,?_⟩
  · rw [hCenters,Finset.card_map,Finset.card_map] at hcount
    rw [hcard]
    exact hcount
  · apply renBushGraphKakeya_frozen_degree_from_avoidance b o V S G q hδ hC hρ hD hm hd K hCV
      (fun p hp t ht h => hHit p (hVP hp) t ht h)
      (fun i t ht h => hHit _ (hq i) t ht h) ?_ ?_ ?_ hsmall (fun i => hDegree _ (hq i))
    · intro p hp
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hp
      obtain ⟨_,_,_,t,ht⟩ := hvalid x hx
      exact ⟨t,fun i => ⟨(ht i).1,by rw [← he]; exact (ht i).2.2.1,(ht i).2.2.2⟩⟩
    · intro p hp i
      exact hdiam p (hVP hp) _ (hq i)
    · intro p hp i u hu
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hp
      have hxEq : f p = x := by rw [← he]; exact (hCenterInv _ (hV' hx)).2
      have h := (hvalid x hx).2.2.1
      change ρ ≤ ‖f (q i)-f p-u‖
      change u ∈ Submodule.span ℝ ((fun j => f (q j)-f p) '' Set.Iio i) at hu
      simp_rw [hqEq,hxEq] at hu ⊢
      exact h i u hu

end
end Falconer
