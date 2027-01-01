import Falconer.RadialAncestryEnvelope
import Falconer.RadialContactMinima
import Falconer.RadialContactRounding

/-! Actual original mass data at all depths give two rounded contact
scales on the same profile. The logarithmic loss is charged once per
contact comparison, not at each intervening mesh depth. -/
open Set
namespace Falconer
noncomputable section

theorem originalMass_rounded_contacts {N : ℕ} (hN : 0 < N)
    {R d s t q err loss : ℝ} (hR : 1 < R)
    (hq : 0 ≤ q) (hqt : q < t) (hts : t < s) (hsd : s ≤ d)
    (herr : err ≤ (s-t)/4) (hloss : 0 ≤ loss)
    (mass : ℕ → ℝ) (hpos : ∀ j ≤ N, 0 < mass j)
    (hprob : ∀ j ≤ N, mass j ≤ 1)
    (hmono : ∀ i j, i ≤ j → j ≤ N → mass j ≤ mass i)
    (hchild : ∀ i j : ℕ, i ≤ j → j ≤ N →
      R^(-(d*((j:ℝ)/N-(i:ℝ)/N)+loss))*mass i ≤ mass j)
    (hF : ∀ i ≤ N, mass i ≤ R^(err-s*((i:ℝ)/N)))
    (hroot : mass 0 = 1)
    (hmesh : 1/(N:ℝ) ≤ radialContactH s t q d) :
    let a := radialContactA s t d
    let h := radialContactH s t q d
    ∃ j k : ℕ, j < k ∧ k ≤ N ∧
      a-1/(N:ℝ) < (j:ℝ)/N ∧
      h-1/(N:ℝ) < (k:ℝ)/N-(j:ℝ)/N ∧
      a/2-2/(N:ℝ) < 2*((j:ℝ)/N)-(k:ℝ)/N ∧
      3*a/2 ≤ 1-(k:ℝ)/N ∧
      (∀ z : ℕ, j ≤ z → z ≤ N →
        t*((z:ℝ)/N-(j:ℝ)/N)-t/N-loss ≤
          ancestryLogMass R (mass z)-ancestryLogMass R (mass j)) ∧
      (∀ z : ℕ, k ≤ z → z ≤ N →
        q*((z:ℝ)/N-(k:ℝ)/N)-q/N-loss ≤
          ancestryLogMass R (mass z)-ancestryLogMass R (mass k)) ∧
      (∀ z : ℕ, z ≤ j → q*((z:ℝ)/N)-err ≤ ancestryLogMass R (mass z)) := by
  let I := Finset.range (N+1)
  have hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  let x := fun j : ℕ => (j:ℝ)/N
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hd : 0 ≤ d := by linarith
  have hs : 0 ≤ s := by linarith
  have ht : 0 ≤ t := by linarith
  have hIn : ∀ j, j ∈ I ↔ j ≤ N := by
    intro j
    simp only [I, Finset.mem_range]
    omega
  have hxi : ∀ i j, x i ≤ x j → i ≤ j := by
    intro i j h
    have h' := (div_le_div_iff_of_pos_right hn).mp h
    exact_mod_cast h'
  obtain ⟨hm0,hmmono,hmlip,hmF,hmsample⟩ :=
    originalMassAncestryEnvelope I hI R d s err loss x mass hR hd hs hsd hloss
      (fun j hj => hpos j ((hIn j).mp hj))
      (fun j hj => hprob j ((hIn j).mp hj))
      (fun i hi j hj hij => hmono i j (hxi i j hij) ((hIn j).mp hj))
      (fun i hi j hj hij => hchild i j (hxi i j hij) ((hIn j).mp hj))
      (fun i hi => hF i ((hIn i).mp hi)) 0 ((hIn 0).mpr (by omega)) (by simp [x]) hroot
  let m := ancestryEnvelope I hI d x (fun j => ancestryLogMass R (mass j))
  change m 0 = 0 at hm0
  change Monotone m at hmmono
  change ∀ u v, |m u-m v| ≤ d*|u-v| at hmlip
  change ∀ u, s*u-err ≤ m u at hmF
  change ∀ k ∈ I, ancestryLogMass R (mass k)-loss ≤ m (x k) ∧
      m (x k) ≤ ancestryLogMass R (mass k) at hmsample
  have hc : Continuous m := (ancestryEnvelope_lipschitz I hI ⟨d,hd⟩ x _).continuous
  have hupper : ∀ u v : ℝ, u ≤ v → m v-m u ≤ d*(v-u) := by
    intro u v huv
    have hh := hmlip v u
    rw [abs_of_nonneg (sub_nonneg.mpr (hmmono huv)), abs_of_nonneg (sub_nonneg.mpr huv)] at hh
    exact hh
  obtain ⟨A,B,hA,hA1,hBA,hBA',hAB,hB1,hSA,hSB,_⟩ :=
    radial_contact_minima hq hqt hts hsd herr m hc hm0
      (fun u v _ _ huv => hmmono huv) (fun u v _ _ huv => hupper u v huv)
      (fun u _ => hmF u)
  have hap : 0 < radialContactA s t d := by
    unfold radialContactA; exact div_pos (sub_pos.mpr hts) (mul_pos (by norm_num) (by linarith))
  have hA0 : 0 ≤ A := hap.le.trans hA
  have hAone : A ≤ 1 := by linarith
  have hB0 : 0 ≤ B := by linarith [show 0 < 1/(N:ℝ) by positivity]
  have hBone : B ≤ 1 := by linarith
  let j := radialContactDepth N A
  let k := radialContactDepth N B
  have hjN : j ≤ N := radialContactDepth_le hA0 hAone
  have hkN : k ≤ N := radialContactDepth_le hB0 hBone
  have hjk : j < k := radialContactDepth_strict hN hA0 hB0 (hmesh.trans hBA)
  obtain ⟨hmA,hmBA,_,hmAB,hmB⟩ := radialContactMesh_margins hN hA0 hB0 hA hBA hBA' hAB hB1
  refine ⟨j,k,hjk,hkN,hmA,hmBA,hmAB,hmB,?_,?_,?_⟩
  · intro z hz0 hz1
    have hw := radialContactMesh_forward hN hA0 ht hmmono
      (fun u hu hu1 => hSA u ⟨hu,hu1⟩)
      (w:=x z) (by exact (div_le_div_iff_of_pos_right hn).mpr (by exact_mod_cast hz0))
      ((div_le_iff₀ hn).mpr (by simpa [x] using (show (z:ℝ) ≤ N by exact_mod_cast hz1)))
    change t*(x z-x j)-t/N ≤ m (x z)-m (x j) at hw
    linarith [(hmsample z ((hIn z).mpr hz1)).2,(hmsample j ((hIn j).mpr hjN)).1]
  · intro z hz0 hz1
    have hw := radialContactMesh_forward hN hB0 hq hmmono
      (fun u hu hu1 => hSB u ⟨hu,hu1⟩)
      (w:=x z) (by exact (div_le_div_iff_of_pos_right hn).mpr (by exact_mod_cast hz0))
      ((div_le_iff₀ hn).mpr (by simpa [x] using (show (z:ℝ) ≤ N by exact_mod_cast hz1)))
    change q*(x z-x k)-q/N ≤ m (x z)-m (x k) at hw
    linarith [(hmsample z ((hIn z).mpr hz1)).2,(hmsample k ((hIn k).mpr hkN)).1]
  · intro z hz
    have hzN := hz.trans hjN
    have hz0 : 0 ≤ x z := by dsimp [x]; positivity
    have hh := mul_le_mul_of_nonneg_right (show q ≤ s by linarith) hz0
    linarith [hmF (x z),(hmsample z ((hIn z).mpr hzN)).2]

end
end Falconer
