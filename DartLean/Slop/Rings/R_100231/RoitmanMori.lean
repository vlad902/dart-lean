module

public import DartLean.Slop.Rings.R_100231.RoitmanLift

@[expose] public section

/-! # Roitman's lifted domain `A` is Mori

M. Roitman, *On Mori domains and commutative rings with CC¹ II*, J. Pure Appl. Algebra **61**
(1989) 53–77, Lemma 2.12 via Theorem 1.2 (with `S = {Zⁿ}`): `A_Z = B[Z, Z⁻¹]` is factorial, and
together with `CC¹` for all `A/(Zᵐ)` (`R_100231.cc1_Z_pow`) and the uniformity of Lemma 1.6
this gives `CC¹` for every `A/(b)`, i.e. `A` is Mori.

Factoriality of `A_Z` is used only through the normal form `b = Zʲ · g` with `g ∈ B[Z]` not
divisible by `Z` (`exists_normal_form`, unique by `normal_form_unique`), and the prime factors
of `g` in the UFD `B[Z]`.
-/

namespace DartLean

namespace R_100231

open LaurentPolynomial Polynomial R_100231 R_100231 R_100231 MoriCC1

variable {σ K : Type*} [Field K]

local notation "P" => Polynomial (MvPolynomial σ K)

theorem toLaurent_X_pow' (t : ℕ) : (toLaurent (X ^ t : P) : E σ K) = T t := by
  simp

theorem T_of_nonneg {k : ℤ} (hk : 0 ≤ k) : (T k : E σ K) = toLaurent (X ^ k.toNat : P) := by
  rw [toLaurent_X_pow']; congr; omega

theorem exists_normal_form {x : E σ K} (hx : x ≠ 0) :
    ∃ (j : ℤ) (g : P), x = T j * toLaurent g ∧ ¬ X ∣ g := by
  obtain ⟨n, f, hf⟩ := exists_T_pow x
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact hx (by simpa [(isUnit_T (R := MvPolynomial σ K) n).ne_zero] using hf.symm)
  obtain ⟨g, hg, hgX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0
  simp only [map_zero, sub_zero] at hg hgX
  generalize rootMultiplicity 0 f = k at hg
  refine ⟨(k : ℤ) - n, g, ?_, hgX⟩
  have : x * T n = T k * toLaurent g := by
    rw [← hf, hg, map_mul, map_pow, toLaurent_X, T_pow]; simp
  calc x = x * T n * T (-(n : ℤ)) := by rw [mul_assoc, ← T_add]; simp
    _ = T ((k : ℤ) - n) * toLaurent g := by
      rw [this, mul_right_comm, ← T_add]; ring_nf

theorem normal_form_unique_aux {j j' : ℤ} {g g' : P} (hjj : j ≤ j')
    (h : (T j * toLaurent g : E σ K) = T j' * toLaurent g') : g = X ^ (j' - j).toNat * g' := by
  have h2 : (toLaurent g : E σ K) = T (j' - j) * toLaurent g' := by
    calc (toLaurent g : E σ K) = T (-j) * (T j * toLaurent g) := by rw [← mul_assoc, ← T_add]; simp
      _ = T (-j) * (T j' * toLaurent g') := by rw [h]
      _ = T (j' - j) * toLaurent g' := by rw [← mul_assoc, ← T_add]; ring_nf
  rw [T_of_nonneg (by omega), ← map_mul] at h2
  exact Polynomial.toLaurent_injective h2

theorem normal_form_unique {j j' : ℤ} {g g' : P}
    (h : (T j * toLaurent g : E σ K) = T j' * toLaurent g') (hg : ¬ X ∣ g) (hg' : ¬ X ∣ g') :
    g = g' := by
  rcases le_total j j' with hjj | hjj
  · have e := normal_form_unique_aux hjj h
    rcases Nat.eq_zero_or_pos (j' - j).toNat with h0 | hpos
    · rw [h0, pow_zero, one_mul] at e; exact e
    · exact (hg ⟨X ^ ((j' - j).toNat - 1) * g', by
        rw [e, ← mul_assoc, ← pow_succ']; congr 2; omega⟩).elim
  · have e := normal_form_unique_aux hjj h.symm
    rcases Nat.eq_zero_or_pos (j - j').toNat with h0 | hpos
    · rw [h0, pow_zero, one_mul] at e; exact e.symm
    · exact (hg' ⟨X ^ ((j - j').toNat - 1) * g, by
        rw [e, ← mul_assoc, ← pow_succ']; congr 2; omega⟩).elim

open Classical in
/-- The `Z`-free part `g` of the normal form `x = Zʲ g`. -/
noncomputable def nf (x : E σ K) : P :=
  if h : ∃ g : P, ∃ j : ℤ, x = T j * toLaurent g ∧ ¬ X ∣ g then h.choose else 0

theorem nf_eq {x : E σ K} {j : ℤ} {g : P} (hx : x = T j * toLaurent g) (hg : ¬ X ∣ g) :
    nf x = g := by
  have h : ∃ g : P, ∃ j : ℤ, x = T j * toLaurent g ∧ ¬ X ∣ g := ⟨g, j, hx, hg⟩
  unfold nf
  simp only [h, ↓reduceDIte]
  obtain ⟨j', hj', hg'⟩ := h.choose_spec
  exact normal_form_unique (hj'.symm.trans hx) hg' hg

variable {D : LiftData σ K}

theorem mem_A_T_mul_toLaurent {k : ℤ} (hk : 0 ≤ k) (g : P) :
    (T k * toLaurent g : E σ K) ∈ A D := by
  rw [T_of_nonneg hk, ← map_mul]; exact mem_A_toLaurent _

/-- The input `hfact` of `MoriCC1.cc1_of_localization_factorial` for Roitman's `A`. -/
theorem hfact (b : A D) (hb : b ≠ 0) :
    (∃ N, b ∣ Z D ^ N) ∨
      ∃ p : A D, p ≠ 0 ∧ (∀ u v, DvdLoc (Z D) p (u * v) → DvdLoc (Z D) p u ∨ DvdLoc (Z D) p v) ∧
        DvdLoc (Z D) p b ∧ ∀ b' s, p * b' = Z D ^ s * b →
          DvdNotUnit (nf (b' : E σ K)) (nf (b : E σ K)) := by
  have hb' : (b : E σ K) ≠ 0 := fun h => hb (Subtype.ext h)
  obtain ⟨j, g, hbj, hgX⟩ := exists_normal_form hb'
  have hg0 : g ≠ 0 := by rintro rfl; exact hb' (by simp [hbj])
  have hnfb : nf (b : E σ K) = g := nf_eq hbj hgX
  by_cases hgu : IsUnit g
  · -- `b` is a unit of `A_Z`: it divides a power of `Z`
    left
    obtain ⟨r, hr, hrg⟩ := Polynomial.isUnit_iff.mp hgu
    obtain ⟨u, rfl⟩ := hr
    refine ⟨j.toNat, ⟨T ((j.toNat : ℤ) - j) * toLaurent (C (↑u⁻¹ : MvPolynomial σ K)),
      mem_A_T_mul_toLaurent (by omega) _⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, coe_Z_pow, hbj, ← hrg]
    change T (j.toNat : ℤ) = T j * toLaurent (C (u : MvPolynomial σ K)) *
      (T ((j.toNat : ℤ) - j) * toLaurent (C (↑u⁻¹ : MvPolynomial σ K)))
    have e : toLaurent (C (u : MvPolynomial σ K)) * toLaurent (C (↑u⁻¹ : MvPolynomial σ K)) =
        (1 : E σ K) := by
      rw [← map_mul, ← C_mul, Units.mul_inv, C_1, map_one]
    calc T (j.toNat : ℤ) = T j * T ((j.toNat : ℤ) - j) * 1 := by rw [← T_add]; ring_nf
      _ = _ := by rw [← e]; ring
  right
  obtain ⟨p0, hp0, hp0g⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  have hprime0 : Prime p0 := hp0.prime
  have hp0X : ¬ X ∣ p0 := fun h => hgX (h.trans hp0g)
  obtain ⟨h0, hh0⟩ := hp0g
  have hp0ne : p0 ≠ 0 := hprime0.ne_zero
  have hXp0 : ¬ p0 ∣ (X : P) := by
    intro h
    obtain ⟨c, hc⟩ := h
    rcases (Polynomial.irreducible_X (R := MvPolynomial σ K)).isUnit_or_isUnit hc with h | h
    · exact hprime0.not_isUnit h
    · exact hp0X ⟨↑h.unit⁻¹, by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  let p : A D := ⟨toLaurent p0, mem_A_toLaurent p0⟩
  have hpE : (p : E σ K) = toLaurent p0 := rfl
  have hpne : (toLaurent p0 : E σ K) ≠ 0 := Polynomial.toLaurent_ne_zero.mpr hp0ne
  refine ⟨p, fun h => hpne (congrArg Subtype.val h), ?_, ?_, ?_⟩
  · -- `p` is prime in `A_Z`
    rintro u v ⟨n, w, hw⟩
    obtain ⟨nu, u', hu'⟩ := exists_T_pow (u : E σ K)
    obtain ⟨nv, v', hv'⟩ := exists_T_pow (v : E σ K)
    obtain ⟨nw, w', hw'⟩ := exists_T_pow (w : E σ K)
    have hE : (T n * ((u : E σ K) * (v : E σ K)) : E σ K) = toLaurent p0 * (w : E σ K) := by
      have := congrArg Subtype.val hw
      rw [Subring.coe_mul, Subring.coe_mul, coe_Z_pow, Subring.coe_mul] at this
      exact this
    have lhs : (toLaurent (X ^ (n + nw) * (u' * v') : P) : E σ K) =
        T nw * T nu * T nv * (T n * ((u : E σ K) * (v : E σ K))) := by
      rw [map_mul, map_mul, Polynomial.toLaurent_X_pow, hu', hv']; push_cast; rw [T_add]; ring
    have rhs : (toLaurent (p0 * (w' * X ^ (nu + nv))) : E σ K) =
        T nw * T nu * T nv * (toLaurent p0 * (w : E σ K)) := by
      rw [map_mul, map_mul, Polynomial.toLaurent_X_pow, hw']; push_cast; rw [T_add]; ring
    have key : toLaurent (X ^ (n + nw) * (u' * v') : P) =
        (toLaurent (p0 * (w' * X ^ (nu + nv))) : E σ K) := by
      rw [lhs, rhs, hE]
    have key' := Polynomial.toLaurent_injective key
    have hdvd : p0 ∣ X ^ (n + nw) * (u' * v') := ⟨_, key'⟩
    rcases hprime0.dvd_or_dvd hdvd with hX | huv
    · exact (hXp0 (hprime0.dvd_of_dvd_pow hX)).elim
    rcases hprime0.dvd_or_dvd huv with ⟨c, hc⟩ | ⟨c, hc⟩
    · left
      refine ⟨nu, ⟨toLaurent c, mem_A_toLaurent c⟩, Subtype.ext ?_⟩
      rw [Subring.coe_mul, Subring.coe_mul, coe_Z_pow]
      change T nu * (u : E σ K) = toLaurent p0 * toLaurent c
      rw [← map_mul, ← hc, hu', mul_comm]
    · right
      refine ⟨nv, ⟨toLaurent c, mem_A_toLaurent c⟩, Subtype.ext ?_⟩
      rw [Subring.coe_mul, Subring.coe_mul, coe_Z_pow]
      change T nv * (v : E σ K) = toLaurent p0 * toLaurent c
      rw [← map_mul, ← hc, hv', mul_comm]
  · -- `p ∣ b` in `A_Z`
    refine ⟨(-j).toNat, ⟨T (((-j).toNat : ℤ) + j) * toLaurent h0,
      mem_A_T_mul_toLaurent (by omega) h0⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, Subring.coe_mul, coe_Z_pow, hbj, hh0, map_mul]
    change T ((-j).toNat : ℤ) * (T j * (toLaurent p0 * toLaurent h0)) =
      toLaurent p0 * (T (((-j).toNat : ℤ) + j) * toLaurent h0)
    rw [T_add]; ring
  · -- dividing by `p` strictly decreases the normal form
    intro b' s hs
    have hsE : (toLaurent p0 : E σ K) * (b' : E σ K) =
        T s * (T j * (toLaurent p0 * toLaurent h0)) := by
      have := congrArg Subtype.val hs
      rw [Subring.coe_mul, Subring.coe_mul, coe_Z_pow, hbj, hh0, map_mul] at this
      simpa using this
    have hb'E : (b' : E σ K) = T (s + j) * toLaurent h0 := by
      refine mul_left_cancel₀ hpne ?_
      rw [hsE, T_add]; ring
    have hh0X : ¬ X ∣ h0 := fun h => hgX (hh0 ▸ dvd_mul_of_dvd_right h p0)
    rw [nf_eq hb'E hh0X, hnfb, hh0]
    refine ⟨fun h => hg0 (by rw [hh0, h, mul_zero]), p0, hprime0.not_isUnit, mul_comm _ _⟩

/-- **Roitman, Lemma 2.12 (with Theorem 1.2).**  If `(B/I)[z]/(z²)` has `CC¹`, then every
`A/(b)`, `b ≠ 0`, has `CC¹`. -/
theorem cc1_all (hQ : CC1 (QZero D.I)) (b : A D) (hb : b ≠ 0) : CC1 (dvdRel b) := by
  have hZ : Z D ≠ 0 := Z_ne_zero
  have hpow : ∀ m, CC1 (dvdRel (Z D ^ m)) := cc1_Z_pow hQ
  have huni : ∀ p : A D, p ≠ 0 → ∃ M, ∀ n c, p ∣ Z D ^ n * c → p ∣ Z D ^ M * c :=
    fun p hp => exists_uniform_pow hZ (fun x y h => Z_dvd_or_of_Z_pow_three_dvd x y h)
      (fun p hp => exists_not_Z_pow_dvd hp) hp
  have hwf : WellFounded (fun x y : A D => DvdNotUnit (nf (x : E σ K)) (nf (y : E σ K))) :=
    InvImage.wf (fun x : A D => nf (x : E σ K)) wellFounded_dvdNotUnit
  exact cc1_of_localization_factorial hZ hpow huni hwf (fun b hb => hfact b hb) b hb

/-- **Roitman's `A` is a Mori domain**, in the repository's `IsDivisorialIdeal` formulation. -/
theorem wellFoundedGT_A (hQ : CC1 (QZero D.I)) :
    WellFoundedGT {I : Ideal (A D) // I ≠ ⊥ ∧ IsDivisorialIdeal I} :=
  wellFoundedGT_divisorial_of_cc1 fun c hc => cc1_all hQ c hc

end R_100231

end DartLean
