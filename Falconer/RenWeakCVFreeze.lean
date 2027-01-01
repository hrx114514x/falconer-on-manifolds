import Falconer.RenWeakCVFrozen
namespace Falconer
noncomputable section
open Set MeasureTheory Finset Metric
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical
variable {d m : ℕ}
set_option maxHeartbeats 2000000

theorem renBushGraphWeak_actual_freeze
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (S : Finset (RenGraphNetTube d))
    (G : Finset ((Fin d → ℤ) × RenGraphNetTube d))
    (Far : (Fin d → ℤ) → (Fin d → ℤ) → Prop) [DecidableRel Far]
    (hP : P.Nonempty)
    {δ C ρ B D M η K : ℝ} (hδ : 0 < δ) (hδ1 : δ≤1) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hB0 : 0 ≤ B) (hD : 0 < D) (hρD : ρ≤D) (hM0 : 0≤M) (hK : 0≤K) (hm : 2 ≤ m) (hd : 0 < d)
    (hdim : m-1 ≤ Module.finrank ℝ (RenKakeyaSpace d))
    (hB : ∀ p ∈ renBushCenters P S (fun p t => (p,t)∈G),
      B ≤ ((renBushFarUnion (renBushPcut P S (fun p t => (p,t)∈G))
        ((renBushTcut P S (fun p t => (p,t)∈G)).filter (fun t => (p,t)∈G))
        (fun p t => (p,t)∈G) (Far p)).card:ℝ))
    (hplate : ∀ p ∈ renBushCenters P S (fun p t => (p,t)∈G),
      ∀ V : Submodule ℝ (RenKakeyaSpace d), Module.finrank ℝ V = m-1 →
      (((renBushPcut P S (fun p t => (p,t)∈G)).filter (fun q =>
        ∃ u ∈ V, ‖renBushPhysicalCenter b o δ q-renBushPhysicalCenter b o δ p-u‖ < ρ)).card:ℝ) ≤ B/2)
    (hbound : ∀ p ∈ P, ‖renBushPhysicalCenter b o δ p‖≤1)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖renBushPhysicalCenter b o δ q-renBushPhysicalCenter b o δ p‖ ≤ D)
    (hHit : ∀ p ∈ P, ∀ t ∈ S, (p,t)∈G →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hDegree : ∀ p ∈ P, ((RenGraphNetTube.pointBush S G p).card:ℝ) ≤ M)
    (hsmall : (m.factorial:ℝ)*(m:ℝ)*(2*(8*(d:ℝ)*C*δ/ρ)) ≤ (ρ/D)^(2*m)/2)
    (hWeak : renWeakCVGraphBound d m (2*(d:ℝ)*(C+1)) η K) :
    ∃ q : Fin m → Fin d → ℤ, (∀ i,q i ∈ P) ∧
    ∃ V : Finset (Fin d → ℤ), V ⊆ renBushCenters P S (fun p t => (p,t)∈G) ∧
      ((renBushCenters P S (fun p t => (p,t)∈G)).card:ℝ)*(B/2)^m ≤
        (V.card:ℝ)*(P.card:ℝ)^m ∧
      (V.card:ℝ) ≤ K*(((ρ/D)^m/2)^2)^(-((d*(m+1):ℕ):ℝ))*δ^(-η)*
        M^((m:ℝ)/((m:ℝ)-1)) := by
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
  · apply renBushGraph_weak_frozen_degree b o V S G q hδ hδ1 hC hρ hρD hD hm hd hM0 hK hWeak
      (fun p hp => hbound p (hVP hp))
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
