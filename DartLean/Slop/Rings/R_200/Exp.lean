module

public import DartLean.Slop.Rings.R_200.Assoc

@[expose] public noncomputable section

/-! # `RING_000200`: the exponential `exp(c Δ)` of `Δ = ∂/∂q₁ ∘ ∂/∂p₁`

On all of `F⟦Γ⟧`, with the Euler-form derivations `X = DN true (2m)` (`∂/∂q₁`) and
`Y = DN false (2m)` (`∂/∂p₁`), `Δ = XY` lowers the `p₁`-exponent of every monomial by one, so
`exp(c Δ) u = ∑ₖ cᵏ/k! Δᵏ u` is the sum of a summable family (`expDN`).  We prove
`exp(c Δ) ∘ exp(c' Δ) = exp((c + c') Δ)` (`expDN_expDN`), so `exp(-Δ)` is bijective.

Generic tool: `SummableFamily.fiber` regroups a summable family by a degree map with finite
fibers (`hsum_fiber`); `sum_antidiagonal_exp` is the degree-`n` part of `exp(A) exp(B) = exp(A+B)`.
-/

namespace DartLean.R_200

open HahnSeries Finset

variable {F : Type*} [Field F]

namespace SummableFamily

variable {α : Type*}

/-- Regroup a summable family along a degree map `deg` with finite fibers `fib n`. -/
def fiber (s : SummableFamily Γ F α) (fib : ℕ → Finset α) (deg : α → ℕ)
    (hfib : ∀ a n, a ∈ fib n ↔ deg a = n) : SummableFamily Γ F ℕ where
  toFun n := ∑ a ∈ fib n, s a
  isPWO_iUnion_support' := s.isPWO_iUnion_support.mono <| Set.iUnion_subset fun n =>
    supp_sum fun a _ g hg => Set.mem_iUnion.2 ⟨a, hg⟩
  finite_co_support' g := ((s.finite_co_support g).image deg).subset fun n hn => by
    change (∑ a ∈ fib n, s a).coeff g ≠ 0 at hn
    rw [coeff_sum] at hn
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨a, hne, (hfib a n).1 ha⟩

theorem fiber_apply (s : SummableFamily Γ F α) (fib : ℕ → Finset α) (deg : α → ℕ) (hfib)
    (n : ℕ) : fiber s fib deg hfib n = ∑ a ∈ fib n, s a := rfl

theorem hsum_fiber (s : SummableFamily Γ F α) (fib : ℕ → Finset α) (deg : α → ℕ) (hfib) :
    (fiber s fib deg hfib).hsum = s.hsum := by
  classical
  ext g
  simp only [HahnSeries.SummableFamily.coeff_hsum, fiber_apply, coeff_sum]
  set f : α → F := fun a => (s a).coeff g
  have hfin : (Function.support f).Finite := s.finite_co_support g
  set S := hfin.toFinset
  have hS : Function.support f ⊆ S := by simp [S]
  rw [finsum_eq_sum_of_support_subset f hS]
  have hfib' : ∀ n, ∑ a ∈ fib n, f a = ∑ a ∈ S with deg a = n, f a := fun n => by
    refine Finset.sum_bij_ne_zero (fun a _ _ => a) (fun a ha hne => ?_)
      (fun _ _ _ _ _ _ h => h) (fun b hb hne => ⟨b, (hfib b n).2 (Finset.mem_filter.1 hb).2,
        hne, rfl⟩) fun _ _ _ => rfl
    exact Finset.mem_filter.2 ⟨by simpa [S] using hne, (hfib a n).1 ha⟩
  simp only [hfib']
  rw [finsum_eq_sum_of_support_subset (s := S.image deg)]
  · exact Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem deg ha) f
  · intro n hn
    obtain ⟨a, ha, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, (Finset.mem_filter.1 ha).1,
      (Finset.mem_filter.1 ha).2⟩)

theorem hsum_eq_of_fiber {β : Type*} (s : SummableFamily Γ F α) (t : SummableFamily Γ F β)
    (fs : ℕ → Finset α) (ds : α → ℕ) (hs : ∀ a n, a ∈ fs n ↔ ds a = n) (ft : ℕ → Finset β)
    (dt : β → ℕ) (ht : ∀ b n, b ∈ ft n ↔ dt b = n)
    (h : ∀ n, ∑ a ∈ fs n, s a = ∑ b ∈ ft n, t b) : s.hsum = t.hsum := by
  rw [← hsum_fiber s fs ds hs, ← hsum_fiber t ft dt ht]
  exact hsum_congr fun n => h n

end SummableFamily

open SummableFamily

/-- The fibers of `(a, b) ↦ a + b`. -/
theorem mem_antidiagonal' (a : ℕ × ℕ) (n : ℕ) : a ∈ antidiagonal n ↔ a.1 + a.2 = n :=
  mem_antidiagonal

variable [CharZero F]

/-- The degree-`n` part of `exp(A) exp(B) = exp(A + B)`. -/
theorem sum_antidiagonal_exp {R : Type*} [CommRing R] [Algebra F R] (A B : R) (n : ℕ) :
    ∑ p ∈ antidiagonal n, ((p.1.factorial : F)⁻¹ * (p.2.factorial : F)⁻¹) • (A ^ p.1 * B ^ p.2) =
      ((n.factorial : F)⁻¹) • (A + B) ^ n := by
  rw [(Commute.all A B).add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain rfl := mem_antidiagonal.1 hp
  rw [← Nat.cast_smul_eq_nsmul F, smul_smul, factorial_choose]

/-! ### `Δ = XY` and its exponential -/

/-- `Δ = ∂/∂q₁ ∘ ∂/∂p₁` (Euler form, `2m` generators). -/
def Dl (F : Type*) [Field F] (m : ℕ) : Module.End F F⟦Γ⟧ :=
  DN F true (2 * m) * DN F false (2 * m)

theorem Dl_pow (m k : ℕ) :
    Dl F m ^ k = DN F true (2 * m) ^ k * DN F false (2 * m) ^ k :=
  (DN_commute true (2 * m)).mul_pow k

omit [CharZero F] in
theorem Bnd.dl {m : ℕ} {x : F⟦Γ⟧} {P : Set Γ} {d : ℕ} (hx : Bnd m x P d) :
    Bnd m (Dl F m x) P (d + 1) :=
  ((hx.dn false).dn true).deg (by simp [δ])

omit [CharZero F] in
theorem Bnd.dl_pow {m : ℕ} {x : F⟦Γ⟧} {P : Set Γ} {d : ℕ} (hx : Bnd m x P d) (k : ℕ) :
    Bnd m ((Dl F m ^ k) x) P (d + k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ih.dl.deg (by omega)

/-- `Δᵏ` applied termwise. -/
def DlFam {α : Type*} (m k : ℕ) (s : SummableFamily Γ F α) : SummableFamily Γ F α :=
  (DNfam true (2 * m))^[k] ((DNfam false (2 * m))^[k] s)

theorem DlFam_apply {α : Type*} (m k : ℕ) (s : SummableFamily Γ F α) (a : α) :
    DlFam m k s a = (Dl F m ^ k) (s a) := by
  rw [DlFam, DNfam_iterate_apply, DNfam_iterate_apply, Dl_pow, mul_apply_eq_comp]

theorem hsum_DlFam {α : Type*} (m k : ℕ) (s : SummableFamily Γ F α) :
    (DlFam m k s).hsum = (Dl F m ^ k) s.hsum := by
  rw [DlFam, hsum_DNfam_iterate, hsum_DNfam_iterate, Dl_pow, mul_apply_eq_comp]

/-- Continuity of `Δᵏ`. -/
theorem hsum_Dl_pow {α : Type*} (m k : ℕ) (s t : SummableFamily Γ F α)
    (h : ∀ a, t a = (Dl F m ^ k) (s a)) : t.hsum = (Dl F m ^ k) s.hsum := by
  rw [← hsum_DlFam]
  exact hsum_congr fun a => by rw [h, DlFam_apply]

/-- The `k`-th term `cᵏ/k! · Δᵏ u`. -/
def expTerm (F : Type*) [Field F] (m : ℕ) (c : F) (u : F⟦Γ⟧) (k : ℕ) : F⟦Γ⟧ :=
  (c ^ k * (k.factorial : F)⁻¹) • (Dl F m ^ k) u

omit [CharZero F] in
theorem Bnd_expTerm (m : ℕ) (c : F) {u : F⟦Γ⟧} {P : Set Γ} {d : ℕ} (hu : Bnd m u P d) (k : ℕ) :
    Bnd m (expTerm F m c u k) P (d + k) :=
  (hu.dl_pow k).smul _

/-- The family of terms of `exp(c Δ) u`. -/
def expFam (m : ℕ) (c : F) (u : F⟦Γ⟧) : SummableFamily Γ F ℕ :=
  mkFam m (expTerm F m c u) id finite_le_id u.support u.isPWO_support
    fun k => (Bnd_expTerm m c (Bnd_self m u) k).deg (by simp)

/-- `exp(c Δ) u = ∑ₖ cᵏ/k! Δᵏ u`. -/
def expDN (m : ℕ) (c : F) (u : F⟦Γ⟧) : F⟦Γ⟧ := (expFam m c u).hsum

omit [CharZero F] in
theorem expFam_apply (m : ℕ) (c : F) (u : F⟦Γ⟧) (k : ℕ) :
    expFam m c u k = expTerm F m c u k := rfl

omit [CharZero F] in
theorem expDN_zero (m : ℕ) (u : F⟦Γ⟧) : expDN m (0 : F) u = u := by
  rw [expDN, hsum_eq_sum _ {0}]
  · simp [expFam_apply, expTerm]
  · intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [expFam_apply, expTerm, zero_pow hk]

omit [CharZero F] in
theorem expDN_add (m : ℕ) (c : F) (u v : F⟦Γ⟧) :
    expDN m c (u + v) = expDN m c u + expDN m c v := by
  rw [expDN, expDN, expDN, ← HahnSeries.SummableFamily.hsum_add]
  exact hsum_congr fun k => by
    simp [expFam_apply, expTerm, HahnSeries.SummableFamily.add_apply]

/-- Every monomial of `exp(c Δ) u` lies in a subgroup `H ⊇ G m 1` containing `supp u`. -/
theorem expDN_support_le {H : AddSubgroup Γ} {m : ℕ} (hH : G m 1 ≤ H) (c : F) {u : F⟦Γ⟧}
    (hu : ∀ g ∈ u.support, g ∈ H) : ∀ g ∈ (expDN m c u).support, g ∈ H := by
  intro g hg
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (HahnSeries.SummableFamily.support_hsum_subset hg)
  rw [expFam_apply, expTerm] at hk
  have hk' := support_smul_subset _ _ hk
  rw [Dl_pow, mul_apply_eq_comp] at hk'
  exact DN_pow_support_le hH true (DN_pow_support_le hH false hu k) k g hk'

/-- The double family `cᵏ/k! · c'ˡ/l! · Δ^{k+l} u`. -/
def exp2Fam (m : ℕ) (c c' : F) (u : F⟦Γ⟧) : SummableFamily Γ F (ℕ × ℕ) :=
  mkFam m (fun kl => (c ^ kl.1 * (kl.1.factorial : F)⁻¹ * (c' ^ kl.2 * (kl.2.factorial : F)⁻¹)) •
      (Dl F m ^ (kl.1 + kl.2)) u) (fun kl => kl.1 + kl.2) finite_le_add u.support
    u.isPWO_support fun kl => (((Bnd_self m u).dl_pow _).smul _).deg (by simp)

/-- `exp(c Δ) ∘ exp(c' Δ) = exp((c + c') Δ)`. -/
theorem expDN_expDN (m : ℕ) (c c' : F) (u : F⟦Γ⟧) :
    expDN m c (expDN m c' u) = expDN m (c + c') u := by
  have h1 : expDN m c (expDN m c' u) = (exp2Fam m c c' u).hsum := by
    refine hsum_row _ _ fun k => ?_
    rw [expFam_apply, expTerm, expDN, ← hsum_DlFam]
    symm
    refine hsum_smul_const _ _ _ fun l => ?_
    rw [row_apply, DlFam_apply, expFam_apply, expTerm, map_smul, smul_smul, ← mul_apply_eq_comp,
      ← pow_add]
    rfl
  rw [h1, expDN]
  refine hsum_eq_of_fiber _ _ antidiagonal (fun kl => kl.1 + kl.2) mem_antidiagonal'
    (fun n => {n}) id (fun a n => by simp) fun n => ?_
  rw [Finset.sum_singleton, expFam_apply, expTerm]
  have hs : ∀ p ∈ antidiagonal n, exp2Fam m c c' u p =
      (c ^ p.1 * (p.1.factorial : F)⁻¹ * (c' ^ p.2 * (p.2.factorial : F)⁻¹)) • (Dl F m ^ n) u :=
    fun p hp => by
      change (_ : F) • (Dl F m ^ (p.1 + p.2)) u = _
      rw [mem_antidiagonal.1 hp]
  rw [Finset.sum_congr rfl hs, ← Finset.sum_smul]
  congr 1
  have := sum_antidiagonal_exp (F := F) (R := F) c c' n
  simp only [smul_eq_mul] at this
  rw [mul_comm, ← this]
  exact Finset.sum_congr rfl fun p _ => by ring

end DartLean.R_200
