module

public import DartLean.Slop.Injectivity.BilateralFICorners
public import DartLean.Slop.Injectivity.BilateralFIOrthogonal
public import DartLean.Slop.Injectivity.OrthogonalShift

@[expose] public section

/-! # The injective hull of a bilateral FI-injective ring is directly finite

A split monomorphism with nonzero defect yields a right ideal of the hull's endomorphism
quotient contained in the image of the ring modulo its radical. The opposite hull gives
regularity in an off-diagonal corner under that defect. Together they produce infinitely many
orthogonal equivalent idempotents modulo the radical, which bilateral FI-injectivity forbids.
-/

namespace DartLean.BilateralFI

/-! ## Orthogonal equivalent idempotents from regular off-diagonal elements -/

section OrthogonalFamily

open Function

/-- Biorthogonal pairs over a larger ring yield orthogonal copies of an idempotent over the
smaller ring when its off-diagonal elements are regular there. -/
theorem exists_orthogonal_family_of_pairs {S H : Type*} [Ring S] [Ring H]
    (j : S →+* H) (hj : Injective j) {p : S} (hp : IsIdempotentElem p) (hp0 : p ≠ 0)
    (hreg : ∀ b : S, p * b = b → b * p = 0 → ∃ a : S, b * a * b = b)
    (β : ℕ → S) (ψ : ℕ → H) (hβ : ∀ i, p * β i = β i) (hβp : ∀ i, β i * p = 0)
    (hψ : ∀ i, j (β i) * ψ i = j p) (hψ0 : ∀ i k, i ≠ k → j (β i) * ψ k = 0) :
    ∃ (q : ℕ → S) (u v : ℕ → S), OrthogonalIdempotents q ∧ q 0 ≠ 0 ∧
      (∀ i, u i * v i = q 0) ∧ (∀ i, q i * v i = v i) := by
  classical
  let Good (n : ℕ) (s : S) : Prop :=
    IsIdempotentElem s ∧ p * s = 0 ∧ s * p = 0 ∧ ∀ m ≥ n, j s * ψ m = 0
  let Pairs (n : ℕ) (s b c : S) : Prop :=
    b * c = p ∧ p * b = b ∧ c * p = c ∧
      p * c = 0 ∧ b * p = 0 ∧ b * s = 0 ∧ s * c = 0 ∧
      ∀ m > n, j (c * b) * ψ m = 0
  have step (n : ℕ) (s : S) (hs : Good n s) : ∃ t : S × S, Pairs n s t.1 t.2 := by
    obtain ⟨hss, hps, hsp, hsψ⟩ := hs
    let b := β n * (1 - s)
    have hpb : p * b = b := by rw [← mul_assoc, hβ]
    have hbp : b * p = 0 := by
      rw [mul_assoc, sub_mul, one_mul, hsp, sub_zero, hβp]
    obtain ⟨a, ha⟩ := hreg b hpb hbp
    have hbψ : ∀ m ≥ n, j b * ψ m = j (β n) * ψ m := by
      intro m hm
      simp only [b, map_mul, map_sub, map_one, mul_assoc]
      rw [sub_mul, one_mul, hsψ m hm, sub_zero]
    have hba : b * a * p = p := by
      apply hj
      have hh := congrArg (fun x : S => j x * ψ n) ha
      rw [map_mul, mul_assoc (j (b * a)), hbψ n le_rfl, hψ] at hh
      simpa only [map_mul] using hh
    let c := (1 - s) * (1 - p) * a * p
    have hbs : b * s = 0 := by
      rw [mul_assoc, sub_mul, one_mul, hss.eq, sub_self, mul_zero]
    refine ⟨(b, c), ?_, hpb, ?_, ?_, hbp, hbs, ?_, ?_⟩
    · change b * ((1 - s) * (1 - p) * a * p) = p
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_sub b, mul_one, hbs, sub_zero,
        mul_sub, mul_one, hbp, sub_zero, hba]
    · change (1 - s) * (1 - p) * a * p * p = _
      rw [mul_assoc, hp.eq]
    · change p * ((1 - s) * (1 - p) * a * p) = 0
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_sub p, mul_one, hps, sub_zero,
        mul_sub, mul_one, hp.eq, sub_self, zero_mul, zero_mul]
    · change s * ((1 - s) * (1 - p) * a * p) = 0
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_sub s, mul_one, hss.eq, sub_self,
        zero_mul, zero_mul, zero_mul]
    · intro m hm
      rw [map_mul, mul_assoc, hbψ m hm.le, hψ0 n m hm.ne, mul_zero]
  let choosePair (n : ℕ) (s : {s : S // Good n s}) : S × S :=
    Classical.choose (step n s s.property)
  have getPair (n : ℕ) (s : {s : S // Good n s}) :
      Pairs n s (choosePair n s).1 (choosePair n s).2 :=
    Classical.choose_spec (step n s s.property)
  have advance (n : ℕ) (s b c : S) (hs : Good n s) (hpair : Pairs n s b c) :
      Good (n + 1) (s + c * b) := by
    obtain ⟨hss, hps, hsp, hsψ⟩ := hs
    obtain ⟨hbc, hpb, hcp, hpc, hbp, hbs, hsc, hcbψ⟩ := hpair
    have hsq : s * (c * b) = 0 := by rw [← mul_assoc, hsc, zero_mul]
    have hqs : c * b * s = 0 := by rw [mul_assoc, hbs, mul_zero]
    have hqq : (c * b) * (c * b) = c * b := by
      rw [← mul_assoc, mul_assoc c b c, hbc, hcp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (s + c * b) * (s + c * b) = s + c * b
      simp only [add_mul, mul_add, hss.eq, hsq, hqs, hqq, add_zero, zero_add]
    · rw [mul_add, hps, ← mul_assoc, hpc, zero_mul, add_zero]
    · rw [add_mul, hsp, mul_assoc, hbp, mul_zero, add_zero]
    · intro m hm
      rw [map_add, add_mul, hsψ m (Nat.le_of_succ_le hm), hcbψ m hm, add_zero]
  let states : (n : ℕ) → {s : S // Good n s} :=
    Nat.rec ⟨0, by simp [Good, IsIdempotentElem]⟩ fun n s =>
      ⟨s + (choosePair n s).2 * (choosePair n s).1,
        advance n s _ _ s.property (getPair n s)⟩
  let b (n : ℕ) := (choosePair n (states n)).1
  let c (n : ℕ) := (choosePair n (states n)).2
  let q (n : ℕ) := c n * b n
  have pairs (n : ℕ) : Pairs n (states n).val (b n) (c n) :=
    getPair n (states n)
  have hbc (n : ℕ) : b n * c n = p := (pairs n).1
  have hpb (n : ℕ) : p * b n = b n := (pairs n).2.1
  have hcp (n : ℕ) : c n * p = c n := (pairs n).2.2.1
  have hbs (n : ℕ) : b n * (states n).val = 0 := (pairs n).2.2.2.2.2.1
  have hsc (n : ℕ) : (states n).val * c n = 0 := (pairs n).2.2.2.2.2.2.1
  have hqq (n : ℕ) : q n * q n = q n := by
    change c n * b n * (c n * b n) = c n * b n
    rw [← mul_assoc, mul_assoc (c n) (b n) (c n), hbc, hcp]
  have hsq (n : ℕ) : (states n).val * q n = 0 := by
    change (states n).val * (c n * b n) = 0
    rw [← mul_assoc, hsc, zero_mul]
  have hqs (n : ℕ) : q n * (states n).val = 0 := by
    change c n * b n * (states n).val = 0
    rw [mul_assoc, hbs, mul_zero]
  have hsuccessor (n : ℕ) : (states (n + 1)).val = (states n).val + q n := rfl
  have habsorb (k n : ℕ) (h : k < n) :
      (states n).val * q k = q k ∧ q k * (states n).val = q k := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [hsuccessor]
      by_cases heq : k = n
      · subst k
        simp [add_mul, mul_add, hsq, hqs, hqq]
      · have hk : k < n := by omega
        obtain ⟨hl, hr⟩ := ih hk
        have hnk : q n * q k = 0 := by rw [← hl, ← mul_assoc, hqs, zero_mul]
        have hkn : q k * q n = 0 := by rw [← hr, mul_assoc, hsq, mul_zero]
        simp [add_mul, mul_add, hl, hr, hnk, hkn]
  have hortho (k n : ℕ) (h : k < n) : q k * q n = 0 ∧ q n * q k = 0 := by
    obtain ⟨hl, hr⟩ := habsorb k n h
    exact ⟨by rw [← hr, mul_assoc, hsq, mul_zero], by rw [← hl, ← mul_assoc, hqs, zero_mul]⟩
  refine ⟨q, (fun i => c 0 * b i), (fun i => c i * b 0), ⟨hqq, ?_⟩, ?_, ?_, ?_⟩
  · intro i k hik
    rcases lt_or_gt_of_ne hik with h | h
    · exact (hortho i k h).1
    · exact (hortho k i h).2
  · intro h
    have hh := congrArg (fun x : S => b 0 * x * c 0) h
    change b 0 * (c 0 * b 0) * c 0 = b 0 * 0 * c 0 at hh
    rw [← mul_assoc, hbc, hpb, hbc, mul_zero, zero_mul] at hh
    exact hp0 hh
  · intro i
    change c 0 * b i * (c i * b 0) = c 0 * b 0
    rw [← mul_assoc, mul_assoc (c 0) (b i) (c i), hbc, hcp]
  · intro i
    change c i * b i * (c i * b 0) = c i * b 0
    rw [← mul_assoc, mul_assoc (c i) (b i) (c i), hbc, hcp]

end OrthogonalFamily

/-! ## Direct finiteness of the hull -/

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "π" => Ideal.Quotient.mk Δ

/-- Bilateral FI-injectivity makes the injective hull of the left regular module directly finite. -/
theorem modDF_hull (hFI : P_108.left R) (hFIop : P_108.right R)
    {ι : R →ₗ[R] E} (hhull : IsInjectiveHull ι) : QuasiContIC.ModDF R E := by
  rintro S ⟨T, hST⟩ ⟨equiv⟩
  by_contra hS
  let v : A := S.subtype ∘ₗ equiv.toLinearMap
  let u : A := equiv.symm.toLinearMap ∘ₗ S.projectionOnto T hST
  have huv : u * v = 1 := by
    ext x
    change equiv.symm (S.projectionOnto T hST (equiv x)) = x
    rw [Submodule.projectionOnto_apply_left, equiv.symm_apply_apply]
  have hvu : v * u ≠ 1 := by
    intro h
    apply hS
    rw [eq_top_iff]
    intro x _
    have hx : v (u x) = x := congrArg (fun g : A => g x) h
    rw [← hx]
    exact (equiv (u x)).property
  obtain ⟨p, e, _, hdp, hpd, he, he0, hep, hfull⟩ := exists_full_corner hFI hhull huv hvu
  obtain ⟨f, hf, hf0, hef, hfe, hreg⟩ := exists_regular_sub_idempotent hFIop he he0
  let j := hullMap hFI hhull
  have hj : Function.Injective j := hullMap_injective hFI hhull
  let F := j f
  let U := π u
  let V := π v
  have hF : IsIdempotentElem F := hf.map j
  have hUV : U * V = 1 := by
    change π u * π v = 1
    rw [← map_mul, huv, map_one]
  have hep' : j e = π p := hep
  have hpF : π p * F = F := by
    change π p * j f = j f
    rw [← hep', ← map_mul, hef]
  have hFp : F * π p = F := by
    change j f * π p = j f
    rw [← hep', ← map_mul, hfe]
  have hup : u * p = 0 := by
    calc
      u * p = (u * (1 - v * u)) * p := by rw [mul_assoc, hdp]
      _ = 0 := by rw [mul_sub, mul_one, ← mul_assoc, huv, one_mul, sub_self, zero_mul]
  have hpv : p * v = 0 := by
    calc
      p * v = p * ((1 - v * u) * v) := by rw [← mul_assoc, hpd]
      _ = 0 := by rw [sub_mul, one_mul, mul_assoc, huv, mul_one, sub_self, mul_zero]
  have hUF : U * F = 0 := by
    rw [← hpF, ← mul_assoc]
    change (π u * π p) * F = 0
    rw [← map_mul, hup, map_zero, zero_mul]
  have hFV : F * V = 0 := by
    rw [← hFp, mul_assoc]
    change F * (π p * π v) = 0
    rw [← map_mul, hpv, map_zero, mul_zero]
  have hmem (i : ℕ) : F * U ^ (i + 1) ∈ Set.range j := by
    rw [show F * U ^ (i + 1) = F * (π p * U ^ (i + 1)) from by rw [← mul_assoc, hFp]]
    obtain ⟨z, hz⟩ := hfull (U ^ (i + 1))
    exact ⟨f * z, by rw [map_mul, hz]⟩
  choose b hb using hmem
  let w (i : ℕ) := V ^ (i + 1) * F
  have hfb (i : ℕ) : f * b i = b i := hj (by
    rw [map_mul, hb, ← mul_assoc, show j f * F = F from hF.eq])
  have hbf (i : ℕ) : b i * f = 0 := hj (by
    rw [map_mul, hb, map_zero]
    change (F * U ^ (i + 1)) * F = 0
    simp [pow_succ U i, mul_assoc, hUF])
  have hbw (i k : ℕ) : j (b i) * w k = if i = k then j f else 0 := by
    rw [hb]
    simpa only [w, Nat.succ.injEq] using shift_products hUV hF hUF hFV (i + 1) (k + 1)
  obtain ⟨q, U', V', hq, hq0, hUV', hV'⟩ :=
    exists_orthogonal_family_of_pairs j hj hf hf0 hreg b w hfb hbf
      (fun i => by simpa using hbw i i) (fun i k hik => by simpa [hik] using hbw i k)
  exact no_orthogonal_family hFI hFIop hhull hq hq0 U' V' hUV' hV'

end DartLean.BilateralFI
