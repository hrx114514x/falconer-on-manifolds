import Falconer.RenBranchStructuredOriginalError

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Arbitrary original integer depth, without divisibility assumptions.
Trim a fixed bounded terminal remainder and keep the exact contact
decomposition of the remaining depth. The original prefix error is
paid independently of the nonlinear-block error. -/
theorem renBranchStructured_arbitrary_depth
    (f : ℕ→ℝ) (D q t e eOrig η : ℝ) (N r m : ℕ)
    (hD : 0<D) (hq : 0≤q) (hqt : q<t) (he : 0≤e) (hη : 0<η)
    (heOrig0 : 0≤eOrig) (heOrig : 2*eOrig≤e)
    (hr : 0<r) (hm : 0<m) (hLarge : 2*r^m≤N)
    (hres : D≤η*r) (hbad : D^2/((m:ℝ)*η^2)≤e)
    (hlong : 2*D<(t-q)/2*((N/r^m:ℕ):ℝ))
    (h0 : f 0=0)
    (hLip : ∀ a b:ℕ,a ≤ b → 0≤f b-f a ∧ f b-f a≤D*((b:ℝ)-a))
    (hPrefix : ∀ i ≤ N,t*(i:ℝ)-eOrig*(N:ℝ)≤f i) :
    ∃ N' ≤ N, N-N'<r^m ∧ (N:ℝ)/2≤N' ∧
    ∃ n : ℕ, n≤r^m ∧ ∃ a b : ℕ→ℕ,
      a n=N' ∧
      (∀ i < n,a i<b i ∧ b i≤N' ∧ b i≤a (i+1)) ∧
      (∀ i < n,(t-q)/2*((N/r^m:ℕ):ℝ)/(2*D)≤(b i:ℝ)-a i ∧
        q+(t-q)/4≤(f (b i)-f (a i))/((b i:ℝ)-a i) ∧
        ∀ x:ℕ,a i ≤ x → x≤b i →
          |f x-f (a i)-((f (b i)-f (a i))/((b i:ℝ)-a i))*((x:ℝ)-a i)|≤
            (32*D*η/(t-q))*((b i:ℝ)-a i)) ∧
      ((t-q)/(4*D))*(((t-q)/2-(1+D)*e)/D)*(N':ℝ)≤
        ∑ i∈Finset.range n,((b i:ℝ)-a i) ∧
      (∀ i ≤ n,
        let c := if i=0 then 0 else b (i-1)
        c≤a i ∧ ∀ x:ℕ,c ≤ x → x≤a i →
          f c+q*((x:ℝ)-c)-2*eOrig*(N':ℝ)≤f x) ∧
      (∑ i∈Finset.range n,((b i:ℝ)-a i))+
        (∑ i∈Finset.range (n+1),((a i:ℝ)-(if i=0 then 0 else b (i-1))))=N' := by
  let R := r^m
  let l := N/R
  let N' := l*R
  have hR : 0<R := by positivity
  have hl : 0<l := by
    apply Nat.div_pos (by omega) hR
  have hNN : N'≤N := Nat.div_mul_le_self _ _
  have hrem : N-N'<R := by
    have hh := Nat.mod_lt N hR
    have he := Nat.mod_add_div N R
    rw [mul_comm R] at he
    change N%R+N'=N at he
    omega
  have hhalf : (N:ℝ)/2≤N' := by
    have hh : N≤2*N' := by
      have hR' : R≤N' := by unfold N'; exact le_mul_of_one_le_left' (by omega : 1≤l)
      omega
    have hh' : (N:ℝ)≤2*N' := by exact_mod_cast hh
    linarith
  have hprefix' (i : ℕ) (hi : i≤N') : t*(i:ℝ)-(2*eOrig)*(N':ℝ)≤f i := by
    have hh := hPrefix i (hi.trans hNN)
    have hmul := mul_le_mul_of_nonneg_left hhalf heOrig0
    nlinarith only [hh,hmul]
  obtain ⟨n,hn,a,b,hend,hord,hregular,hhigh,hgap,hsum⟩ := renBranchStructured_exact_depth_with_original_error
    f D q t e (2*eOrig) η l r m hD hq hqt he hη (by positivity) heOrig hl hr hm hres hbad
    hlong h0 hLip hprefix'
  exact ⟨N',hNN,hrem,hhalf,n,hn,a,b,hend,hord,hregular,hhigh,hgap,hsum⟩

end
end Falconer
