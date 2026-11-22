module

public import DartLean.Slop.NCAdicCompletion.Chain

/-! # Comparison isomorphisms between noncommutative `I`-adic completions

Generic ring isomorphisms between `NCAdicCompletion`s of a (not necessarily commutative) ring,
for two-sided ideals.

* `NCAdicCompletion.map`: a ring hom `φ : R →+* R'` with `∀ n, ∃ k, φ (Iᵏ) ⊆ Jⁿ` induces
  `R̂_I →+* R̂'_J`, levelwise `R ⧸ Iᵏ → R' ⧸ Jⁿ` (`levelMap`). It is functorial (`map_map`,
  `map_id`) and bijective when every level map `R ⧸ Iⁿ → R' ⧸ Jⁿ` is (`map_bijective`).
* **(C0) Cofinal powers** (`equivOfCofinal`): if the chains `(Iⁿ)` and `(Jⁿ)` are mutually
  cofinal then `R̂_I ≃+* R̂_J`.
* **(C2) Quotient by a deep ideal** (`equivQuotientOfLePow`): if `T ≤ Iⁿ` for all `n` then
  `R̂_I ≃+* (R ⧸ T)^_{I (R ⧸ T)}`.
* **(C1) CRT splitting** (`piEquivOfCofinal`): for pairwise comaximal two-sided ideals `P i ⊇ S`
  (finitely many) with `∀ n, ∃ m, ⨅ i, P i ^ m ≤ Sⁿ`, `R̂_S ≃+* Π i, R̂_{P i}`. The levelwise
  surjectivity uses a noncommutative Chinese remainder theorem
  (`exists_sub_mem_of_pairwise_sup_eq_top`).

To transport a left principal ideal ring structure along these, use Mathlib's
`IsPrincipalIdealRing.of_surjective` (with `RingEquiv.surjective`) and the `Pi` instance. -/

@[expose] public section

open Submodule

namespace NCAdicCompletion

/-! ### Functoriality -/

section Map

variable {R R' R'' : Type*} [Ring R] [Ring R'] [Ring R'']
variable (I : Ideal R) (J : Ideal R') (K : Ideal R'') [I.IsTwoSided] [J.IsTwoSided]
  [K.IsTwoSided]

/-- The ring hom `R ⧸ Iᵏ → R' ⧸ Jⁿ` induced by `φ : R →+* R'` with `φ (Iᵏ) ⊆ Jⁿ`. -/
def levelMap (φ : R →+* R') {k n : ℕ} (h : ∀ r ∈ I ^ k, φ r ∈ J ^ n) :
    R ⧸ (I ^ k • ⊤ : Ideal R) →+* R' ⧸ (J ^ n • ⊤ : Ideal R') :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp φ) fun a ha ↦ by
    rw [smul_top_eq_pow] at ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow]
    exact h a ha

@[simp]
theorem levelMap_mk (φ : R →+* R') {k n : ℕ} (h : ∀ r ∈ I ^ k, φ r ∈ J ^ n) (r : R) :
    levelMap I J φ h (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (φ r) :=
  rfl

/-- Two level maps out of different levels of the same compatible family agree. -/
theorem levelMap_val_eq (φ : R →+* R') (x : NCAdicCompletion I R) {k k' n : ℕ}
    (h : ∀ r ∈ I ^ k, φ r ∈ J ^ n) (h' : ∀ r ∈ I ^ k', φ r ∈ J ^ n) :
    levelMap I J φ h (x.val k) = levelMap I J φ h' (x.val k') := by
  rcases le_total k k' with hk | hk
  · rw [← x.property hk]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k')
    rw [← hr]
    rfl
  · rw [← x.property hk]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    rw [← hr]
    rfl

theorem transitionMap_levelMap (φ : R →+* R') {k m n : ℕ} (hmn : m ≤ n)
    (h : ∀ r ∈ I ^ k, φ r ∈ J ^ n) (z : R ⧸ (I ^ k • ⊤ : Ideal R)) :
    transitionMap J R' hmn (levelMap I J φ h z) =
      levelMap I J φ (fun r hr ↦ Ideal.pow_le_pow_right hmn (h r hr)) z := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem levelMap_transitionMap (φ : R →+* R') {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ r ∈ I ^ m, φ r ∈ J ^ m) (hn : ∀ r ∈ I ^ n, φ r ∈ J ^ n)
    (z : R ⧸ (I ^ n • ⊤ : Ideal R)) :
    levelMap I J φ hm (transitionMap I R hmn z) = transitionMap J R' hmn (levelMap I J φ hn z) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- The ring hom `R̂_I →+* R̂'_J` induced by `φ : R →+* R'` with `∀ n, ∃ k, φ (Iᵏ) ⊆ Jⁿ`. -/
noncomputable def map (φ : R →+* R') (hφ : ∀ n, ∃ k, ∀ r ∈ I ^ k, φ r ∈ J ^ n) :
    NCAdicCompletion I R →+* NCAdicCompletion J R' where
  toFun x := ⟨fun n ↦ levelMap I J φ (hφ n).choose_spec (x.val (hφ n).choose), fun {m n} hmn ↦ by
    rw [transitionMap_levelMap]
    exact levelMap_val_eq I J φ x _ _⟩
  map_one' := ext fun n ↦ map_one (levelMap I J φ (hφ n).choose_spec)
  map_mul' x y := ext fun n ↦ map_mul (levelMap I J φ (hφ n).choose_spec) (x.val _) (y.val _)
  map_zero' := ext fun n ↦ map_zero (levelMap I J φ (hφ n).choose_spec)
  map_add' x y := ext fun n ↦ map_add (levelMap I J φ (hφ n).choose_spec) (x.val _) (y.val _)

/-- The level `n` of `map φ x` is computed from *any* level `k` of `x` with `φ (Iᵏ) ⊆ Jⁿ`. -/
theorem map_val (φ : R →+* R') (hφ : ∀ n, ∃ k, ∀ r ∈ I ^ k, φ r ∈ J ^ n)
    (x : NCAdicCompletion I R) {k n : ℕ} (h : ∀ r ∈ I ^ k, φ r ∈ J ^ n) :
    (map I J φ hφ x).val n = levelMap I J φ h (x.val k) :=
  levelMap_val_eq I J φ x _ _

@[simp]
theorem map_ofRingHom (φ : R →+* R') (hφ : ∀ n, ∃ k, ∀ r ∈ I ^ k, φ r ∈ J ^ n) (r : R) :
    map I J φ hφ (ofRingHom I r) = ofRingHom J (φ r) :=
  ext fun _ ↦ rfl

theorem map_map (φ : R →+* R') (ψ : R' →+* R'') (hφ : ∀ n, ∃ k, ∀ r ∈ I ^ k, φ r ∈ J ^ n)
    (hψ : ∀ n, ∃ k, ∀ r ∈ J ^ k, ψ r ∈ K ^ n)
    (hψφ : ∀ n, ∃ k, ∀ r ∈ I ^ k, ψ.comp φ r ∈ K ^ n) (x : NCAdicCompletion I R) :
    map J K ψ hψ (map I J φ hφ x) = map I K (ψ.comp φ) hψφ x := by
  refine ext fun n ↦ ?_
  obtain ⟨k, hk⟩ := hψ n
  obtain ⟨k', hk'⟩ := hφ k
  rw [map_val J K ψ hψ _ hk, map_val I J φ hφ x hk',
    map_val I K (ψ.comp φ) hψφ x (k := k') fun r hr ↦ hk _ (hk' r hr)]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k')
  rw [← hr]
  rfl

theorem map_id (hid : ∀ n, ∃ k, ∀ r ∈ I ^ k, RingHom.id R r ∈ I ^ n)
    (x : NCAdicCompletion I R) : map I I (RingHom.id R) hid x = x := by
  refine ext fun n ↦ ?_
  rw [map_val I I (RingHom.id R) hid x (k := n) fun r hr ↦ hr]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hr]
  rfl

/-- `map φ` is bijective as soon as `φ (Iⁿ) ⊆ Jⁿ` and every level map `R ⧸ Iⁿ → R' ⧸ Jⁿ` is
bijective. -/
theorem map_bijective (φ : R →+* R') (hlev : ∀ n, ∀ r ∈ I ^ n, φ r ∈ J ^ n)
    (hbij : ∀ n, Function.Bijective (levelMap I J φ (hlev n))) :
    Function.Bijective (map I J φ fun n ↦ ⟨n, hlev n⟩) := by
  refine ⟨fun x y hxy ↦ ext fun n ↦ (hbij n).injective ?_, fun y ↦ ?_⟩
  · rw [← map_val I J φ (fun n ↦ ⟨n, hlev n⟩) x (hlev n),
      ← map_val I J φ (fun n ↦ ⟨n, hlev n⟩) y (hlev n), hxy]
  · let e : ∀ n, R ⧸ (I ^ n • ⊤ : Ideal R) ≃+* R' ⧸ (J ^ n • ⊤ : Ideal R') :=
      fun n ↦ RingEquiv.ofBijective _ (hbij n)
    have he : ∀ n z, e n z = levelMap I J φ (hlev n) z := fun _ _ ↦ rfl
    refine ⟨⟨fun n ↦ (e n).symm (y.val n), fun {m n} hmn ↦ (e m).injective ?_⟩, ?_⟩
    · rw [he, levelMap_transitionMap I J φ hmn (hlev m) (hlev n), ← he, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply, y.property hmn]
    · refine ext fun n ↦ (map_val I J φ (fun n ↦ ⟨n, hlev n⟩) _ (hlev n)).trans ?_
      rw [← he]
      exact (e n).apply_symm_apply _

end Map

/-! ### (C0) Mutually cofinal chains of powers -/

section Cofinal

variable {R : Type*} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]

/-- **(C0)** If the chains of powers of `I` and `J` are mutually cofinal, the `I`-adic and
`J`-adic completions are isomorphic. -/
noncomputable def equivOfCofinal (hIJ : ∀ n, ∃ m, I ^ m ≤ J ^ n) (hJI : ∀ n, ∃ m, J ^ m ≤ I ^ n) :
    NCAdicCompletion I R ≃+* NCAdicCompletion J R :=
  let f := map I J (RingHom.id R) fun n ↦ (hIJ n).imp fun _ h r hr ↦ h hr
  let g := map J I (RingHom.id R) fun n ↦ (hJI n).imp fun _ h r hr ↦ h hr
  { toFun := f
    invFun := g
    left_inv := fun x ↦ by
      rw [map_map _ _ _ _ _ _ _ fun n ↦ ⟨n, fun r hr ↦ hr⟩]
      exact map_id I _ x
    right_inv := fun x ↦ by
      rw [map_map _ _ _ _ _ _ _ fun n ↦ ⟨n, fun r hr ↦ hr⟩]
      exact map_id J _ x
    map_mul' := map_mul f
    map_add' := map_add f }

theorem equivOfCofinal_ofRingHom (hIJ : ∀ n, ∃ m, I ^ m ≤ J ^ n)
    (hJI : ∀ n, ∃ m, J ^ m ≤ I ^ n) (r : R) :
    equivOfCofinal I J hIJ hJI (ofRingHom I r) = ofRingHom J r :=
  map_ofRingHom _ _ _ _ r

/-- **(C0)**, special case: if `I ≤ S` and `S ^ k ≤ I` then `R̂_S ≃+* R̂_I`. -/
noncomputable def equivOfLeOfPowLe (S : Ideal R) [S.IsTwoSided] (hIS : I ≤ S) (k : ℕ)
    (hSI : S ^ k ≤ I) : NCAdicCompletion S R ≃+* NCAdicCompletion I R :=
  equivOfCofinal S I
    (fun n ↦ ⟨(k + 1) * n, by
      induction n with
      | zero => simp [Submodule.pow_zero]
      | succ n ih =>
        rw [Nat.mul_succ, Submodule.pow_add _ k.succ_ne_zero, Submodule.pow_succ]
        exact Ideal.mul_mono ih ((Ideal.pow_le_pow_right k.le_succ).trans hSI)⟩)
    (fun n ↦ ⟨n, Ideal.pow_right_mono hIS n⟩)

end Cofinal

/-! ### (C2) Quotient by an ideal contained in every power -/

section Quotient

variable {R : Type*} [Ring R] (I T : Ideal R) [I.IsTwoSided] [T.IsTwoSided]

omit [I.IsTwoSided] in
/-- `Ideal.map` commutes with powers along a surjective ring hom (no commutativity needed). -/
theorem map_pow_of_surjective {R' : Type*} [Ring R'] (f : R →+* R') (hf : Function.Surjective f)
    (n : ℕ) : (I ^ n).map f = (I.map f) ^ n := by
  induction n with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top, Ideal.map_top]
  | succ n ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ, ← ih]
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (Submodule.mul_le.mpr fun a ha b hb ↦ ?_))
      (Submodule.mul_le.mpr fun a ha b hb ↦ ?_)
    · rw [Ideal.mem_comap, map_mul]
      exact Submodule.mul_mem_mul (Ideal.mem_map_of_mem f ha) (Ideal.mem_map_of_mem f hb)
    · obtain ⟨a', ha', rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp ha
      obtain ⟨b', hb', rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hb
      rw [← map_mul]
      exact Ideal.mem_map_of_mem f (Submodule.mul_mem_mul ha' hb')

omit [I.IsTwoSided] in
theorem mk_mem_map_pow_iff (hT : ∀ n, T ≤ I ^ n) (n : ℕ) (r : R) :
    Ideal.Quotient.mk T r ∈ (I.map (Ideal.Quotient.mk T)) ^ n ↔ r ∈ I ^ n := by
  rw [← map_pow_of_surjective I (Ideal.Quotient.mk T) Ideal.Quotient.mk_surjective, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.mpr (hT n)]

/-- **(C2)** If `T ≤ Iⁿ` for every `n`, then the `I`-adic completion of `R` is the
`I (R ⧸ T)`-adic completion of `R ⧸ T`. -/
noncomputable def equivQuotientOfLePow (hT : ∀ n, T ≤ I ^ n) :
    NCAdicCompletion I R ≃+* NCAdicCompletion (I.map (Ideal.Quotient.mk T)) (R ⧸ T) :=
  RingEquiv.ofBijective _ <| map_bijective I (I.map (Ideal.Quotient.mk T)) (Ideal.Quotient.mk T)
    (fun n r hr ↦ (mk_mem_map_pow_iff I T hT n r).mpr hr) fun n ↦ by
      refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun z ↦ ?_⟩
      · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [levelMap_mk, Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow,
          mk_mem_map_pow_iff I T hT] at hz
        rw [Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow]
        exact hz
      · obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
        exact ⟨Ideal.Quotient.mk _ r, rfl⟩

end Quotient

/-! ### (C1) Chinese remainder splitting -/

section CRT

variable {R : Type*} [Ring R]

/-- **Noncommutative Chinese remainder theorem** (surjectivity): for finitely many pairwise
comaximal two-sided ideals `Q i`, any family of targets `t i` has a common lift `r` with
`r - t i ∈ Q i` for all `i`. -/
theorem exists_sub_mem_of_pairwise_sup_eq_top {ι : Type*} [Finite ι] (Q : ι → Ideal R)
    [∀ i, (Q i).IsTwoSided] (hQ : ∀ i j, i ≠ j → Q i ⊔ Q j = ⊤) (t : ι → R) :
    ∃ r, ∀ i, r - t i ∈ Q i := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ i, ∃ a ∈ Q i, ∃ e ∈ ⨅ j ∈ Finset.univ.erase i, Q j, a + e = 1 := fun i ↦
    Submodule.mem_sup.mp <| (Ideal.sup_iInf_eq_top fun j hj ↦
      hQ i j (Ne.symm (Finset.ne_of_mem_erase hj))).symm ▸ Submodule.mem_top
  choose a ha e he hae using key
  have he' : ∀ i j, i ≠ j → e j ∈ Q i := fun i j hij ↦ by
    have := he j
    simp only [Submodule.mem_iInf] at this
    exact this i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  refine ⟨∑ j, t j * e j, fun i ↦ ?_⟩
  have h2 : ∑ j, t j * e j - t i = ∑ j ∈ Finset.univ.erase i, t j * e j - t i * a i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_eq_sub_iff_add_eq_add]
    calc t i * e i + ∑ j ∈ Finset.univ.erase i, t j * e j + t i * a i
        = ∑ j ∈ Finset.univ.erase i, t j * e j + t i * (a i + e i) := by rw [mul_add]; abel
      _ = ∑ j ∈ Finset.univ.erase i, t j * e j + t i := by rw [hae, mul_one]
  rw [h2]
  refine sub_mem (sum_mem fun j hj ↦ Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ (ha i))
  exact he' i j (Ne.symm (Finset.ne_of_mem_erase hj))

/-- Two representatives of levels `k`, `l` of the same compatible family agree modulo
`I ^ min k l`. -/
theorem sub_mem_pow_min (I : Ideal R) [I.IsTwoSided] (x : NCAdicCompletion I R) {k l : ℕ}
    {s s' : R} (hs : Ideal.Quotient.mk _ s = x.val k) (hs' : Ideal.Quotient.mk _ s' = x.val l) :
    s - s' ∈ I ^ min k l := by
  rw [← Chain.mk_eq_mk_iff]
  have h1 : Ideal.Quotient.mk (I ^ min k l • ⊤ : Ideal R) s = x.val (min k l) := by
    rw [← x.property (min_le_left k l), ← hs]; rfl
  have h2 : Ideal.Quotient.mk (I ^ min k l • ⊤ : Ideal R) s' = x.val (min k l) := by
    rw [← x.property (min_le_right k l), ← hs']; rfl
  rw [h1, h2]

variable {ι : Type*} [Finite ι] (P : ι → Ideal R) [∀ i, (P i).IsTwoSided] (S : Ideal R)
  [S.IsTwoSided]

/-- The componentwise map `R̂_S →+* Π i, R̂_{P i}` for `S ≤ P i`. -/
noncomputable def toPi (hSP : ∀ i, S ≤ P i) :
    NCAdicCompletion S R →+* ∀ i, NCAdicCompletion (P i) R :=
  RingHom.pi fun i ↦ map S (P i) (RingHom.id R) fun n ↦
    ⟨n, fun _ hr ↦ Ideal.pow_right_mono (hSP i) n hr⟩

theorem toPi_bijective (hP : ∀ i j, i ≠ j → P i ⊔ P j = ⊤) (hSP : ∀ i, S ≤ P i)
    (hcof : ∀ n, ∃ m, (⨅ i, P i ^ m) ≤ S ^ n) : Function.Bijective (toPi P S hSP) := by
  have hcof' : ∀ n, ∃ m, n ≤ m ∧ (⨅ i, P i ^ m) ≤ S ^ n := fun n ↦ by
    obtain ⟨m, hm⟩ := hcof n
    exact ⟨max m n, le_max_right m n, le_trans (iInf_mono fun i ↦
      Ideal.pow_le_pow_right (le_max_left m n)) hm⟩
  have hlev : ∀ i n, ∀ r ∈ S ^ n, RingHom.id R r ∈ P i ^ n := fun i n _ hr ↦
    Ideal.pow_right_mono (hSP i) n hr
  have hval : ∀ (x : NCAdicCompletion S R) i n, (toPi P S hSP x i).val n =
      levelMap S (P i) (RingHom.id R) (hlev i n) (x.val n) := fun x i n ↦
    map_val S (P i) _ _ x (hlev i n)
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ext fun n ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨m, hnm, hm⟩ := hcof' n
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val m)
    have hri : ∀ i, r ∈ P i ^ m := fun i ↦ by
      have h := congrArg (fun z ↦ z.val m) (congrFun hx i)
      simp only [hval, ← hr, levelMap_mk] at h
      rw [← smul_top_eq_pow, ← Ideal.Quotient.eq_zero_iff_mem]
      exact h
    rw [← x.property hnm, ← hr]
    change Ideal.Quotient.mk (S ^ n • ⊤ : Ideal R) r = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow]
    exact hm (Submodule.mem_iInf _ |>.mpr hri)
  · choose m hnm hm using hcof'
    choose t ht using fun i k ↦ Ideal.Quotient.mk_surjective ((y i).val k)
    have hcrt : ∀ n, ∃ r, ∀ i, r - t i (m n) ∈ P i ^ m n := fun n ↦
      exists_sub_mem_of_pairwise_sup_eq_top (fun i ↦ P i ^ m n)
        (fun i j hij ↦ Ideal.pow_sup_pow_eq_top (hP i j hij)) _
    choose r hr using hcrt
    -- `r n ≡ t i (m n) (mod P i ^ m n)`, and the `t i` are compatible.
    have hmin : ∀ a b i, r b - r a ∈ P i ^ min (m a) (m b) := fun a b i ↦ by
      have e : r b - r a = (r b - t i (m b)) - (r a - t i (m a)) + (t i (m b) - t i (m a)) := by
        abel
      rw [e]
      refine add_mem (sub_mem (Ideal.pow_le_pow_right (min_le_right _ _) (hr b i))
        (Ideal.pow_le_pow_right (min_le_left _ _) (hr a i))) ?_
      rw [min_comm]
      exact sub_mem_pow_min (P i) (y i) (ht i (m b)) (ht i (m a))
    have hC : ∀ a b, a ≤ b → r b - r a ∈ S ^ a := fun a b hab ↦ by
      have hmem : r b - r a ∈ ⨅ i, P i ^ min (m a) (m b) := Submodule.mem_iInf _ |>.mpr (hmin a b)
      rcases le_total (m a) (m b) with h | h
      · rw [min_eq_left h] at hmem
        exact hm a hmem
      · rw [min_eq_right h] at hmem
        exact Ideal.pow_le_pow_right hab (hm b hmem)
    refine ⟨Chain.ofCauchy S r hC, funext fun i ↦ ext fun n ↦ ?_⟩
    rw [hval]
    change Ideal.Quotient.mk (P i ^ n • ⊤ : Ideal R) (r n) = (y i).val n
    rw [← (y i).property (hnm n), ← ht i (m n)]
    change _ = Ideal.Quotient.mk (P i ^ n • ⊤ : Ideal R) (t i (m n))
    rw [Chain.mk_eq_mk_iff]
    exact Ideal.pow_le_pow_right (hnm n) (hr n i)

/-- **(C1)** For finitely many pairwise comaximal two-sided ideals `P i ⊇ S` whose powers'
intersections are cofinal in the powers of `S`, `R̂_S ≃+* Π i, R̂_{P i}`. -/
noncomputable def piEquivOfCofinal (hP : ∀ i j, i ≠ j → P i ⊔ P j = ⊤) (hSP : ∀ i, S ≤ P i)
    (hcof : ∀ n, ∃ m, (⨅ i, P i ^ m) ≤ S ^ n) :
    NCAdicCompletion S R ≃+* ∀ i, NCAdicCompletion (P i) R :=
  RingEquiv.ofBijective (toPi P S hSP) (toPi_bijective P S hP hSP hcof)

end CRT

end NCAdicCompletion
