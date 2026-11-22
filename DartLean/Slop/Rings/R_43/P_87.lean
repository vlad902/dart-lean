module

public import DartLean.Slop.Modules.ColonCoherence
public import DartLean.Slop.Rings.R_43.P_176
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-! # `RING_000043` is coherent (`PROP_000087`)

By Glaz's colon criterion (`ColonCoherence.coherent_of_fg_colon`) it suffices that `(I : a)` is
finitely generated for every finitely generated ideal `I` of `R_43 = ℤ ⋉ M`,
`M = ⨁_p ℤ/p`.  Two kinds of ideals are always finitely generated:

* **an ideal `J` containing some `x` with `x.fst ≠ 0`** (`fg_of_exists_fst_ne_zero`): if
  `J.fst = dℤ` (`d ≠ 0`, attained by `y₀ ∈ J`) then `J = R y₀ + (J ∩ F_d)`, where `F_d` is the
  finite ideal `0 ⋉ ⨁_{p ∣ d} ℤ/p`: every `m ∈ M` is `d u + w` with `w` supported on primes
  dividing `d`, and `(0, d u) = y₀ (0, u)`;
* **an ideal inside `F_S = 0 ⋉ ⨁_{p ∈ S} ℤ/p` for a finite set `S` of primes** — it is finite.

A finitely generated `I ⊆ 0 ⋉ M` lies in some `F_S`.  Then `(I : a)` contains `(d, 0)`, `d > 0`
the exponent of `a.snd`, if `a.fst = 0`, and lies in `F_{S ∪ {p ∣ a.fst}}` otherwise.  If
`I ⊄ 0 ⋉ M`, then `(I : a) ⊇ I` is of the first kind. -/

namespace R_43

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_43` (definitionally `R_43`). -/
local notation "T" => TrivSqZeroExt ℤ R_43M

open R_43 (comp eq_zero_of_comp)

/-- `F_S = 0 ⋉ ⨁_{p ∈ S} ℤ/p`. -/
noncomputable def F (S : Set Nat.Primes) : Ideal T where
  carrier := {x | x.fst = 0 ∧ ∀ p ∉ S, comp p x.snd = 0}
  add_mem' := by
    rintro x y ⟨hx0, hx⟩ ⟨hy0, hy⟩
    refine ⟨by rw [fst_add, hx0, hy0, add_zero], fun p hp => ?_⟩
    rw [snd_add, map_add, hx p hp, hy p hp, add_zero]
  zero_mem' := ⟨fst_zero, fun p _ => by rw [snd_zero, map_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx0, hx⟩
    refine ⟨by rw [smul_eq_mul, fst_mul, hx0, mul_zero], fun p hp => ?_⟩
    rw [smul_eq_mul, TrivInt.snd_mul', hx0, zero_smul, add_zero, map_zsmul, hx p hp, smul_zero]

theorem mem_F {S : Set Nat.Primes} {x : T} :
    x ∈ F S ↔ x.fst = 0 ∧ ∀ p ∉ S, comp p x.snd = 0 := Iff.rfl

/-- `F_S` is finite for finite `S`, so every ideal inside it is finitely generated. -/
theorem fg_of_le_F {S : Set Nat.Primes} (hS : S.Finite) {J : Ideal T} (hJ : J ≤ F S) : J.FG := by
  have : Finite S := hS.to_subtype
  have hfin : (F S : Set T).Finite := by
    refine Set.Finite.of_finite_image (f := fun x : T => fun p : S => comp p x.snd)
      (Set.toFinite _) ?_
    rintro x ⟨hx0, hx⟩ y ⟨hy0, hy⟩ hxy
    refine TrivSqZeroExt.ext (hx0.trans hy0.symm) (sub_eq_zero.mp (eq_zero_of_comp fun p => ?_))
    rw [map_sub, sub_eq_zero]
    by_cases hp : p ∈ S
    · exact congrFun hxy ⟨p, hp⟩
    · rw [hx p hp, hy p hp]
  refine ⟨(hfin.subset hJ).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact Submodule.span_eq J

theorem finite_dvd {d : ℤ} (hd : d ≠ 0) : {p : Nat.Primes | ((p : ℕ) : ℤ) ∣ d}.Finite := by
  refine ((Set.finite_Iic d.natAbs).preimage Subtype.val_injective.injOn).subset fun p hp => ?_
  have h1 : (p : ℕ) ∣ d.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hp
    rwa [Int.natAbs_natCast] at this
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hd) h1

/-- The components of `m` vanish off a finite set of primes. -/
theorem finite_support (m : R_43M) : {p : Nat.Primes | comp p m ≠ 0}.Finite := by
  classical
  refine (DFinsupp.support (β := fun p : Nat.Primes => ZMod (p : ℕ)) m).finite_toSet.subset ?_
  intro p hp
  exact (DFinsupp.mem_support_iff (f := (m : Π₀ p : Nat.Primes, ZMod (p : ℕ)))).mpr hp

/-- **Splitting off the `d`-divisible part**: `m = d u + w` with `w` supported on primes `∣ d`. -/
theorem exists_decomp (d : ℤ) (m : DirectSum Nat.Primes fun p : Nat.Primes => ZMod (p : ℕ)) :
    ∃ u w : R_43M, m = d • u + w ∧ ∀ p : Nat.Primes, ¬ ((p : ℕ) : ℤ) ∣ d → comp p w = 0 := by
  induction m using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by rw [smul_zero, add_zero]; rfl, fun p _ => map_zero _⟩
  | of p c =>
    have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    by_cases hpd : ((p : ℕ) : ℤ) ∣ d
    · refine ⟨0, R_43M.single p c, by rw [smul_zero, zero_add]; rfl, fun q hq => ?_⟩
      have hqp : q ≠ p := fun h => hq (h ▸ hpd)
      exact DirectSum.of_eq_of_ne (β := fun p : Nat.Primes => ZMod (p : ℕ)) p q c hqp
    · have hd : (d : ZMod (p : ℕ)) ≠ 0 := fun h =>
        hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      refine ⟨R_43M.single p ((d : ZMod (p : ℕ))⁻¹ * c), 0, ?_, fun _ _ => map_zero _⟩
      rw [add_zero, R_43.single_zsmul, zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      rfl
  | add x y hx hy =>
    obtain ⟨u, w, rfl, hw⟩ := hx
    obtain ⟨u', w', rfl, hw'⟩ := hy
    refine ⟨u + u', w + w', by rw [smul_add]; abel, fun p hp => ?_⟩
    rw [map_add, hw p hp, hw' p hp, add_zero]

/-- **An ideal with an element of nonzero first coordinate is finitely generated.** -/
theorem fg_of_exists_fst_ne_zero {J : Ideal T} {x : T} (hxJ : x ∈ J) (hx : x.fst ≠ 0) :
    J.FG := by
  set Jf : Ideal ℤ := J.map (TrivInt.fstR R_43M) with hJf
  set d : ℤ := Submodule.IsPrincipal.generator Jf with hd
  have hJfd : Jf = Ideal.span {d} := (Ideal.span_singleton_generator Jf).symm
  have hsurj : Function.Surjective (TrivInt.fstR R_43M) := fun n => ⟨inl n, rfl⟩
  have hmem : ∀ y ∈ J, d ∣ y.fst := fun y hy => by
    have : y.fst ∈ Jf := Ideal.mem_map_of_mem _ hy
    rwa [hJfd, Ideal.mem_span_singleton] at this
  obtain ⟨y₀, hy₀J, hy₀⟩ : ∃ y₀ ∈ J, y₀.fst = d := by
    have : d ∈ Jf := by rw [hJfd]; exact Ideal.mem_span_singleton_self d
    exact (Ideal.mem_map_iff_of_surjective _ hsurj).mp this
  have hd0 : d ≠ 0 := fun h => hx (zero_dvd_iff.mp (h ▸ hmem x hxJ))
  have hS := finite_dvd hd0
  have hle : J ≤ Ideal.span {y₀} ⊔ (J ⊓ F {p | ((p : ℕ) : ℤ) ∣ d}) := by
    intro y hy
    obtain ⟨k, hk⟩ := hmem y hy
    obtain ⟨u, w, huw, hw⟩ := exists_decomp d (y - inl k * y₀).snd
    have hz0 : (y - inl k * y₀).fst = 0 := by
      rw [fst_sub, fst_mul, fst_inl, hy₀, hk, mul_comm, sub_self]
    have hy₀u : y₀ * inr u = inr (d • u) := by
      rw [TrivInt.mul_inr, hy₀]
    have hyeq : y = inl k * y₀ + y₀ * inr u + inr w := by
      have hz : y - inl k * y₀ = inr (d • u + w) := by
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [hz0, fst_inr]
        · rw [snd_inr, ← huw]
      rw [hy₀u, add_assoc, ← inr_add, ← hz]
      abel
    have hwJ : (inr w : T) ∈ J := by
      have : (inr w : T) = y - inl k * y₀ - y₀ * inr u := by rw [hyeq]; abel
      rw [this]
      exact J.sub_mem (J.sub_mem hy (J.mul_mem_left _ hy₀J)) (J.mul_mem_right _ hy₀J)
    rw [hyeq]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ⟨hwJ, ?_⟩)
    · exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · exact ⟨fst_inr _ _, fun p hp => by rw [snd_inr]; exact hw p hp⟩
  have heq : J = Ideal.span {y₀} ⊔ (J ⊓ F {p | ((p : ℕ) : ℤ) ∣ d}) :=
    le_antisymm hle (sup_le (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hy₀J)
      inf_le_left)
  rw [heq]
  exact (Submodule.fg_span_singleton _).sup (fg_of_le_F hS inf_le_right)

/-- A finitely generated ideal inside `0 ⋉ M` lies in some `F_S`, `S` finite. -/
theorem exists_le_F {I : Ideal T} (hI : I.FG) (h0 : ∀ x ∈ I, x.fst = 0) :
    ∃ S : Set Nat.Primes, S.Finite ∧ I ≤ F S := by
  obtain ⟨G, hG⟩ := hI
  refine ⟨⋃ g ∈ G, {p | comp p (g : T).snd ≠ 0},
    G.finite_toSet.biUnion fun g _ => finite_support _, ?_⟩
  rw [← hG, Ideal.span_le]
  intro g hg
  refine ⟨h0 g (hG ▸ Ideal.subset_span hg), fun p hp => ?_⟩
  by_contra hne
  exact hp (Set.mem_biUnion hg hne)

/-- **Colon ideals of finitely generated ideals are finitely generated.** -/
theorem fg_colon (I : Ideal T) (hI : I.FG) (a : T) : (I.colon {a}).FG := by
  by_cases hex : ∃ x ∈ I, x.fst ≠ 0
  · obtain ⟨x, hxI, hx⟩ := hex
    refine fg_of_exists_fst_ne_zero (x := x) ?_ hx
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact I.mul_mem_right _ hxI
  · push Not at hex
    obtain ⟨S, hS, hIS⟩ := exists_le_F hI hex
    by_cases ha : a.fst = 0
    · obtain ⟨d, hd, hda⟩ := R_43.exists_pos_zsmul_eq_zero a.snd
      refine fg_of_exists_fst_ne_zero (x := inl (d : ℤ)) ?_ (by rw [fst_inl]; omega)
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      have : (inl (d : ℤ) : T) * a = 0 := by
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [fst_mul, fst_inl, ha, mul_zero, fst_zero]
        · rw [TrivInt.snd_mul', fst_inl, snd_inl, ha, hda, zero_smul, add_zero, snd_zero]
      rw [this]
      exact I.zero_mem
    · refine fg_of_le_F (hS.union (finite_dvd ha)) fun r hr => ?_
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr
      obtain ⟨hra0, hra⟩ := mem_F.mp (hIS hr)
      rw [fst_mul] at hra0
      have hr0 : r.fst = 0 := (mul_eq_zero.mp hra0).resolve_right ha
      refine ⟨hr0, fun p hp => ?_⟩
      have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hp
      have h1 := hra p hp.1
      rw [TrivInt.snd_mul', hr0, zero_smul, zero_add, map_zsmul, zsmul_eq_mul] at h1
      have hne : (a.fst : ZMod (p : ℕ)) ≠ 0 := fun h =>
        hp.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      exact (mul_eq_zero.mp h1).resolve_left hne

end R_43

/-- **`RING_000043` is (left) coherent** (`PROP_000087`). -/
@[dart_ring_property]
theorem P_87_left_R_43 : P_87.left R_43 :=
  ColonCoherence.coherent_of_fg_colon (R := TrivSqZeroExt ℤ R_43M) R_43.fg_colon

end DartLean
