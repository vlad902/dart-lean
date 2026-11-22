module

public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Socle.LoewySeries
public import TauCeti.RingTheory.Jacobson.MulOpposite

@[expose] public section

/-! # The Ginn–Moss theorem: a Noetherian ring with essential socle is Artinian

S. M. Ginn and P. B. Moss, *Finitely embedded modules over Noetherian rings*, Bull. Amer. Math.
Soc. **81** (1975), 709–710: if `R` is left and right Noetherian and the (one-sided) socle of `R`
is essential, then `R` is Artinian.  (Also Faith, *Rings and Things*, Theorem 7.8, p. 140.)

Ginn and Moss's proof (with `e = 1`, `T = R` in their Theorem 3) combines two lemmas, both
formalized here in the left-handed reading of this repo:

* **Lemma 2** (here: Mewborn–Winton, already in `DartLean/Slop/Annihilators/Singular.lean`): the annihilator of an
  essential one-sided ideal of a Noetherian ring is nilpotent.
* **Lemma 1** (T. H. Lenagan, *Artinian ideals in Noetherian rings*, Proc. AMS **51** (1975)):
  if `R` is left Noetherian and `M` is an `(R,S)`-bimodule, finitely generated over `R` and of
  finite length over `S`, then `R / ann_R(M)` is left Artinian.  The proof here is a reconstruction (`isArtinian_quotient_colon`):
  - by induction over pairs of sub-bimodules `N ≤ N'` it suffices to treat a pair with no
    sub-bimodule strictly between (`isArtinian_colon_of_cover`), using that
    `(N : P) (P : N') ⊆ (N : N')` (`isArtinian_quotient_of_mul_mem`);
  - for such a pair `R̄ = R / (N : N')` is a prime left Noetherian ring;
  - the `R̄`-torsion of `N'/N` (elements with essential annihilator) is a sub-bimodule, and it is
    not all of `N'/N` because finitely many `S`-generators would then be killed by one nonzero
    element of `R̄`; so `N'/N` is torsion-free, and every regular `c ∈ R̄` acts injectively, hence
    (finite `S`-length) bijectively, on `N'/N`;
  - the inverse `φ` of `c` is `S`-linear; the ascending chain `R̄ (φʲ xᵢ)ᵢ` in the Noetherian
    module `(N'/N)ᵏ` (`xᵢ` the `S`-generators) stabilizes, which writes `φ` as left multiplication
    by an element of `R̄`, i.e. `c` is a unit of `R̄`;
  - a semiprime left Goldie ring whose regular elements are units is semisimple
    (`Goldie.isSemisimpleRing_of_forall_isUnit`).

The assembly (`isArtinianRing_of_isEssential_socle`): with `K = soc(_B B)` essential, its right
annihilator `L` is nilpotent (Lemma 2), `B / L` is right Artinian (Lemma 1 for the bimodule
`_B K_B` with the roles of the sides exchanged), so `B` is right Artinian (`L`-adic filtration),
hence semiprimary, hence left Artinian too (Hopkins–Levitzki).
-/

universe u

namespace DartLean

namespace GinnMoss

/-! ### Artinian quotients glued along products of ideals -/

section Glue

variable {R : Type*} [Ring R]

/-- A finitely generated module killed by a left ideal `b` with `R ⧸ b` Artinian is Artinian:
it is a quotient of `(R ⧸ b)ⁿ`. -/
theorem isArtinian_of_finite_of_smul_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (b : Ideal R) (hb : IsArtinian R (R ⧸ b))
    (hM : ∀ β ∈ b, ∀ m : M, β • m = 0) : IsArtinian R M := by
  classical
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let g : Fin n → (R ⧸ b) →ₗ[R] M := fun i =>
    b.liftQ (LinearMap.toSpanSingleton R M (v i)) fun β hβ => by
      simp [hM β hβ (v i)]
  let f : (Fin n → R ⧸ b) →ₗ[R] M := ∑ i, (g i).comp (LinearMap.proj i)
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hv, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i (Submodule.Quotient.mk 1), ?_⟩
    simp only [f, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Function.eval]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [g]
  have := hb
  exact isArtinian_of_surjective _ f hf

/-- **Gluing.**  If `c ≤ a`, `b · a ⊆ c`, and `R ⧸ a`, `R ⧸ b` are Artinian, then so is
`R ⧸ c` (`R` left Noetherian): `a / c` is finitely generated and killed by `b`. -/
theorem isArtinian_quotient_of_mul_mem [IsNoetherianRing R] {a b c : Ideal R} (hca : c ≤ a)
    (hbac : ∀ β ∈ b, ∀ α ∈ a, β * α ∈ c) (ha : IsArtinian R (R ⧸ a))
    (hb : IsArtinian R (R ⧸ b)) : IsArtinian R (R ⧸ c) := by
  set P : Submodule R (R ⧸ c) := Submodule.map c.mkQ a with hPdef
  have hP : IsArtinian R P := by
    refine isArtinian_of_finite_of_smul_eq_zero b hb ?_
    rintro β hβ ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    ext
    simp only [Submodule.coe_smul, Submodule.mkQ_apply, Submodule.coe_zero]
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    exact hbac β hβ y hy
  have hQ : IsArtinian R ((R ⧸ c) ⧸ P) :=
    isArtinian_of_linearEquiv (Submodule.quotientQuotientEquivQuotient c a hca).symm
  exact (isArtinian_iff_submodule_quotient P).mpr ⟨hP, hQ⟩

/-- **A left Noetherian ring that is Artinian modulo a nilpotent ideal is left Artinian.** -/
theorem isArtinianRing_of_isNilpotent [IsNoetherianRing R] (I : Ideal R) (hI : IsNilpotent I)
    (h : IsArtinian R (R ⧸ I)) : IsArtinianRing R := by
  have key : ∀ k : ℕ, IsArtinian R (R ⧸ I ^ (k + 1)) := by
    intro k
    induction k with
    | zero => rwa [zero_add, Submodule.pow_one]
    | succ k ih =>
      refine isArtinian_quotient_of_mul_mem (a := I ^ (k + 1)) (b := I)
        (Ideal.pow_le_pow_right (Nat.le_succ _)) (fun β hβ α hα => ?_) ih h
      rw [Submodule.pow_succ' (M := I) (Nat.succ_ne_zero k)]
      exact Submodule.mul_mem_mul hβ hα
  obtain ⟨n, hn⟩ := hI
  have hbot : I ^ (n + 1) = ⊥ := by rw [Submodule.pow_succ, hn, Submodule.zero_eq_bot, Submodule.bot_mul]
  have := key n
  rw [hbot] at this
  exact isArtinian_of_linearEquiv (Submodule.quotEquivOfEqBot ⊥ rfl)

end Glue

/-! ### Lenagan's lemma -/

section Lenagan

variable {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module S M]

variable (R) in
/-- An `S`-submodule of `M` that is stable under the (commuting) `R`-action: a sub-bimodule. -/
def IsBi (P : Submodule S M) : Prop := ∀ (r : R) (m : M), m ∈ P → r • m ∈ P

/-- The colon ideal `(N : N') = {r | r N' ⊆ N}` of a pair of sub-bimodules. -/
def colon (N N' : Submodule S M) (hN : IsBi R N) : Ideal R where
  carrier := {r | ∀ m ∈ N', r • m ∈ N}
  add_mem' {a b} ha hb m hm := by rw [add_smul]; exact N.add_mem (ha m hm) (hb m hm)
  zero_mem' m _ := by rw [zero_smul]; exact N.zero_mem
  smul_mem' x r hr m hm := by rw [smul_eq_mul, mul_smul]; exact hN x _ (hr m hm)

theorem mem_colon {N N' : Submodule S M} {hN : IsBi R N} {r : R} :
    r ∈ colon N N' hN ↔ ∀ m ∈ N', r • m ∈ N := Iff.rfl

theorem colon_isTwoSided {N N' : Submodule S M} (hN : IsBi R N) (hN' : IsBi R N') :
    (colon N N' hN).IsTwoSided :=
  ⟨fun b ha m hm => by rw [mul_smul]; exact ha _ (hN' b m hm)⟩

variable [SMulCommClass R S M]

/-- **Primeness of `R / (N : N')`** when no sub-bimodule lies strictly between `N` and `N'`. -/
theorem mem_colon_or_mem_colon_of_cover {N N' : Submodule S M} (hN : IsBi R N)
    (hN' : IsBi R N') (hle : N ≤ N')
    (hcov : ∀ P : Submodule S M, IsBi R P → N ≤ P → P ≤ N' → P = N ∨ P = N') {a b : R}
    (hab : ∀ r : R, a * r * b ∈ colon N N' hN) :
    a ∈ colon N N' hN ∨ b ∈ colon N N' hN := by
  by_contra! h
  obtain ⟨ha, hb⟩ := h
  let P : Submodule S M :=
    { carrier := {x | x ∈ N' ∧ ∀ r : R, (a * r) • x ∈ N}
      add_mem' := fun {x y} hx hy => ⟨N'.add_mem hx.1 hy.1, fun r => by
        rw [smul_add]; exact N.add_mem (hx.2 r) (hy.2 r)⟩
      zero_mem' := ⟨N'.zero_mem, fun r => by rw [smul_zero]; exact N.zero_mem⟩
      smul_mem' := fun s x hx => ⟨N'.smul_mem s hx.1, fun r => by
        rw [smul_comm]; exact N.smul_mem s (hx.2 r)⟩ }
  have hPbi : IsBi R P := fun r' x hx =>
    ⟨hN' r' x hx.1, fun r => by rw [← mul_smul, mul_assoc]; exact hx.2 (r * r')⟩
  rcases hcov P hPbi (fun x hx => ⟨hle hx, fun r => hN _ x hx⟩) (fun x hx => hx.1) with hP | hP
  · apply hb
    intro m hm
    have hmem : b • m ∈ P := ⟨hN' b m hm, fun r => by rw [← mul_smul]; exact hab r m hm⟩
    rw [hP] at hmem
    exact hmem
  · apply ha
    intro m hm
    have hmem : m ∈ P := hP ▸ hm
    simpa using hmem.2 1

/-- The identity of `R ⧸ I`, as a semilinear map along `R → R ⧸ I`: it identifies the
`R`-submodules of `R ⧸ I` with the left ideals of the ring `R ⧸ I`. -/
def quotSemilinear (I : Ideal R) [I.IsTwoSided] : R ⧸ I →ₛₗ[Ideal.Quotient.mk I] R ⧸ I :=
  ⟨.id _, fun _ _ ↦ rfl⟩

omit [SMulCommClass R S M] in
theorem isArtinian_quotient_iff (I : Ideal R) [I.IsTwoSided] :
    IsArtinian R (R ⧸ I) ↔ IsArtinianRing (R ⧸ I) :=
  (quotSemilinear I).isArtinian_iff_of_bijective Function.bijective_id

omit [SMulCommClass R S M] in
theorem isNoetherianRing_quotient [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided] :
    IsNoetherianRing (R ⧸ I) :=
  ((quotSemilinear I).isNoetherian_iff_of_bijective Function.bijective_id).mp inferInstance

/-- **Lenagan's lemma, the critical case.**  If no sub-bimodule lies strictly between `N < N'`,
then `R ⧸ (N : N')` is left Artinian (indeed semisimple).  See the module docstring. -/
theorem isArtinian_colon_of_cover [IsNoetherianRing R] [IsNoetherian R M] [IsArtinian S M]
    [IsNoetherian S M] {N N' : Submodule S M} (hN : IsBi R N) (hN' : IsBi R N') (hlt : N < N')
    (hcov : ∀ P : Submodule S M, IsBi R P → N ≤ P → P ≤ N' → P = N ∨ P = N') :
    IsArtinian R (R ⧸ colon N N' hN) := by
  classical
  set I := colon N N' hN with hIdef
  have : I.IsTwoSided := colon_isTwoSided hN hN'
  have hle : N ≤ N' := hlt.le
  set π : R →+* R ⧸ I := Ideal.Quotient.mk I with hπdef
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπ0 : ∀ r, π r = 0 ↔ r ∈ I := fun r => Ideal.Quotient.eq_zero_iff_mem
  have hπeq : ∀ r r', π r = π r' ↔ r - r' ∈ I := fun r r' => Ideal.Quotient.eq
  have hRN : IsNoetherianRing (R ⧸ I) := isNoetherianRing_quotient I
  have hItop : I ≠ ⊤ := by
    intro h
    apply hlt.not_ge
    intro m hm
    have h1 : (1 : R) ∈ I := h ▸ Submodule.mem_top
    simpa using h1 m hm
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  -- `R ⧸ I` is prime
  have hprime : ∀ a b : R ⧸ I, (∀ r : R ⧸ I, a * r * b = 0) → a = 0 ∨ b = 0 := by
    intro a b hab
    obtain ⟨a, rfl⟩ := hπs a
    obtain ⟨b, rfl⟩ := hπs b
    have h : ∀ r, a * r * b ∈ I := fun r =>
      (hπ0 _).mp (by rw [map_mul, map_mul]; exact hab (π r))
    rcases mem_colon_or_mem_colon_of_cover hN hN' hle hcov h with h | h
    · exact Or.inl ((hπ0 a).mpr h)
    · exact Or.inr ((hπ0 b).mpr h)
  have hsemi := Goldie.semiprime_of_prime hprime
  have hwf : WellFoundedGT (Submodule (R ⧸ I) (R ⧸ I)) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing hRN
  have hdim : HasFiniteUniformDimension (R ⧸ I) (R ⧸ I) :=
    hasFiniteUniformDimension_of_wellFoundedGT hwf
  -- the annihilator of `m` modulo `N`, as a left ideal of `R ⧸ I`
  let 𝔞 : M → Ideal (R ⧸ I) := fun m =>
    { carrier := {x | ∃ y : R, π y = x ∧ y • m ∈ N}
      add_mem' := by
        rintro _ _ ⟨y, rfl, hy⟩ ⟨z, rfl, hz⟩
        exact ⟨y + z, map_add _ _ _, by rw [add_smul]; exact N.add_mem hy hz⟩
      zero_mem' := ⟨0, map_zero _, by rw [zero_smul]; exact N.zero_mem⟩
      smul_mem' := by
        rintro c _ ⟨y, rfl, hy⟩
        obtain ⟨c, rfl⟩ := hπs c
        exact ⟨c * y, by rw [map_mul, smul_eq_mul], by rw [mul_smul]; exact hN c _ hy⟩ }
  have mem𝔞 : ∀ m ∈ N', ∀ y : R, π y ∈ 𝔞 m ↔ y • m ∈ N := by
    intro m hm y
    constructor
    · rintro ⟨y', hy', h⟩
      have hd : y - y' ∈ I := (hπeq y y').mp hy'.symm
      have := N.add_mem (hd m hm) h
      rwa [sub_smul, sub_add_cancel] at this
    · intro h
      exact ⟨y, rfl, h⟩
  -- the torsion sub-bimodule `Z`
  let Z : Submodule S M :=
    { carrier := {m | m ∈ N' ∧ IsEssential (𝔞 m)}
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨N'.add_mem hx hy, IsEssential.mono ?_ (essential_inf hx' hy')⟩
        rintro z ⟨hzx, hzy⟩
        obtain ⟨z, rfl⟩ := hπs z
        rw [mem𝔞 _ (N'.add_mem hx hy), smul_add]
        exact N.add_mem ((mem𝔞 _ hx z).mp hzx) ((mem𝔞 _ hy z).mp hzy)
      zero_mem' := ⟨N'.zero_mem, IsEssential.mono (fun z _ => by
          obtain ⟨z, rfl⟩ := hπs z
          exact ⟨z, rfl, by rw [smul_zero]; exact N.zero_mem⟩) isEssential_top⟩
      smul_mem' := by
        rintro s m ⟨hm, hess⟩
        refine ⟨N'.smul_mem s hm, IsEssential.mono (fun z hz => ?_) hess⟩
        obtain ⟨z, rfl⟩ := hπs z
        refine (mem𝔞 _ (N'.smul_mem s hm) z).mpr ?_
        rw [smul_comm]
        exact N.smul_mem s ((mem𝔞 _ hm z).mp hz) }
  have hZbi : IsBi R Z := by
    rintro r m ⟨hm, hess⟩
    refine ⟨hN' r m hm, IsEssential.mono (fun z hz => ?_)
      (essential_comap (LinearMap.mulRight (R ⧸ I) (π r)) hess)⟩
    obtain ⟨z, rfl⟩ := hπs z
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, ← map_mul, mem𝔞 _ hm] at hz
    refine (mem𝔞 _ (hN' r m hm) z).mpr ?_
    rw [← mul_smul]
    exact hz
  have hNZ : N ≤ Z := fun m hm => ⟨hle hm, IsEssential.mono (fun z _ => by
    obtain ⟨z, rfl⟩ := hπs z
    exact ⟨z, rfl, hN z m hm⟩) isEssential_top⟩
  obtain ⟨k, x, hx⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian N')
  have hxN' : ∀ i, x i ∈ N' := fun i => hx ▸ Submodule.subset_span ⟨i, rfl⟩
  have hZ : Z = N := by
    rcases hcov Z hZbi hNZ (fun m hm => hm.1) with h | h
    · exact h
    · exfalso
      have hess : IsEssential (Finset.univ.inf fun i => 𝔞 (x i)) :=
        Finset.inf_induction isEssential_top (fun _ h1 _ h2 => essential_inf h1 h2)
          (fun i _ => by
            have : x i ∈ Z := h ▸ hxN' i
            exact this.2)
      have hne : (Finset.univ.inf fun i => 𝔞 (x i)) ≠ ⊥ := by
        have := hess ⊤ top_ne_bot
        rwa [inf_top_eq] at this
      obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨d, rfl⟩ := hπs d
      apply hd0
      rw [hπ0]
      intro m hm
      rw [← hx] at hm
      obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hm
      rw [Finset.smul_sum]
      refine N.sum_mem fun i _ => ?_
      rw [smul_comm]
      exact N.smul_mem _ ((mem𝔞 _ (hxN' i) d).mp
        (Finset.inf_le (f := fun i => 𝔞 (x i)) (Finset.mem_univ i) hd))
  -- regular elements act injectively modulo `N`
  have hinj : ∀ c : R, π c ∈ nonZeroDivisors (R ⧸ I) → ∀ m ∈ N', c • m ∈ N → m ∈ N := by
    intro c hc m hm hcm
    have hessm : IsEssential (𝔞 m) := by
      refine IsEssential.mono ?_ (Goldie.isEssential_range_mulRight hdim hc.2)
      rintro _ ⟨v, rfl⟩
      obtain ⟨v, rfl⟩ := hπs v
      rw [LinearMap.mulRight_apply, ← map_mul, mem𝔞 _ hm, mul_smul]
      exact hN v _ hcm
    have : m ∈ Z := ⟨hm, hessm⟩
    rwa [hZ] at this
  have hreg : ∀ c : R, π c ∈ nonZeroDivisors (R ⧸ I) → ∀ j : ℕ,
      π (c ^ j) ∈ nonZeroDivisors (R ⧸ I) := fun c hc j => by
    rw [map_pow]; exact pow_mem hc j
  -- ... and surjectively modulo `N` (finite length over `S`)
  have hsurj : ∀ c : R, π c ∈ nonZeroDivisors (R ⧸ I) → ∀ m ∈ N', ∃ w ∈ N', c • w - m ∈ N := by
    intro c hc
    let Q : ℕ → Submodule S M := fun j =>
      { carrier := {y | ∃ w ∈ N', y - c ^ j • w ∈ N}
        add_mem' := by
          rintro y y' ⟨w, hw, h⟩ ⟨w', hw', h'⟩
          refine ⟨w + w', N'.add_mem hw hw', ?_⟩
          convert N.add_mem h h' using 1
          rw [smul_add]; abel
        zero_mem' := ⟨0, N'.zero_mem, by simp⟩
        smul_mem' := by
          rintro s y ⟨w, hw, h⟩
          refine ⟨s • w, N'.smul_mem s hw, ?_⟩
          rw [smul_comm (c ^ j) s w, ← smul_sub]
          exact N.smul_mem s h }
    have hstep : ∀ j, Q (j + 1) ≤ Q j := by
      rintro j y ⟨w, hw, h⟩
      refine ⟨c • w, hN' c w hw, ?_⟩
      rw [smul_smul, ← pow_succ]
      exact h
    obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := S) (M := M)
      ⟨fun j => OrderDual.toDual (Q j), fun a b hab => antitone_nat_of_succ_le hstep hab⟩
    have hQ : Q n = Q (n + 1) := hn (n + 1) (Nat.le_succ n)
    intro m hm
    have hmem : c ^ n • m ∈ Q (n + 1) := by
      rw [← hQ]
      exact ⟨m, hm, by simp⟩
    obtain ⟨w, hw, h⟩ := hmem
    refine ⟨w, hw, ?_⟩
    have : m - c • w ∈ N := hinj (c ^ n) (hreg c hc n) _ (N'.sub_mem hm (hN' c w hw))
      (by rw [smul_sub, smul_smul, ← pow_succ]; exact h)
    rw [← neg_sub]
    exact N.neg_mem this
  -- ... hence are units (the chain argument)
  have hunit : ∀ c : R, π c ∈ nonZeroDivisors (R ⧸ I) → IsUnit (π c) := by
    intro c hc
    choose w hwN' hw using fun (j : ℕ) (i : Fin k) => hsurj (c ^ j) (hreg c hc j) (x i) (hxN' i)
    let NR : Submodule R M :=
      { carrier := N
        add_mem' := N.add_mem
        zero_mem' := N.zero_mem
        smul_mem' := hN }
    let Npi : Submodule R (Fin k → M) := Submodule.pi Set.univ fun _ => NR
    let Y : ℕ → Submodule R (Fin k → M) := fun j => Npi ⊔ Submodule.span R {w j}
    have hstep : ∀ j, Y j ≤ Y (j + 1) := by
      intro j
      refine sup_le le_sup_left ?_
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hδ : c • w (j + 1) - w j ∈ Npi := by
        refine Submodule.mem_pi.mpr fun i _ => ?_
        change c • w (j + 1) i - w j i ∈ N
        refine hinj (c ^ j) (hreg c hc j) _ (N'.sub_mem (hN' c _ (hwN' _ i)) (hwN' j i)) ?_
        rw [smul_sub, smul_smul, ← pow_succ]
        convert N.sub_mem (hw (j + 1) i) (hw j i) using 1
        abel
      have heq : w j = c • w (j + 1) - (c • w (j + 1) - w j) := by abel
      rw [SetLike.mem_coe, heq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_left hδ)
    obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance)
      ⟨Y, monotone_nat_of_le_succ hstep⟩
    have hmem : w (n + 1) ∈ Y n := by
      rw [show Y n = Y (n + 1) from hn (n + 1) (Nat.le_succ n)]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    obtain ⟨δ, hδ, z, hz, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hwr : ∀ i, w (n + 1) i - r • w n i ∈ N := by
      intro i
      have h1 : δ i ∈ N := (Submodule.mem_pi.mp hδ) i (Set.mem_univ i)
      have h2 := congrFun hsum i
      simp only [Pi.add_apply, Pi.smul_apply] at h2
      rw [← h2, add_sub_cancel_right]
      exact h1
    have hcU : ∀ (j : ℕ) (s : Fin k → S),
        c ^ j • (∑ i, s i • w j i) - ∑ i, s i • x i ∈ N := by
      intro j s
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine N.sum_mem fun i _ => ?_
      rw [smul_comm, ← smul_sub]
      exact N.smul_mem _ (hw j i)
    have hUN' : ∀ (j : ℕ) (s : Fin k → S), ∑ i, s i • w j i ∈ N' := fun j s =>
      N'.sum_mem fun i _ => N'.smul_mem _ (hwN' j i)
    have G : ∀ m ∈ N', ∀ u ∈ N', ∀ u' ∈ N', c ^ (n + 1) • u - m ∈ N → c ^ n • u' - m ∈ N →
        u - r • u' ∈ N := by
      intro m hm u hu u' hu' h1 h2
      rw [← hx] at hm
      obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hm
      have e1 : ∑ i, s i • w (n + 1) i - u ∈ N :=
        hinj (c ^ (n + 1)) (hreg c hc _) _ (N'.sub_mem (hUN' _ s) hu) (by
          rw [smul_sub]
          convert N.sub_mem (hcU (n + 1) s) h1 using 1
          abel)
      have e2 : ∑ i, s i • w n i - u' ∈ N :=
        hinj (c ^ n) (hreg c hc _) _ (N'.sub_mem (hUN' _ s) hu') (by
          rw [smul_sub]
          convert N.sub_mem (hcU n s) h2 using 1
          abel)
      have e3 : ∑ i, s i • w (n + 1) i - r • ∑ i, s i • w n i ∈ N := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine N.sum_mem fun i _ => ?_
        rw [smul_comm r (s i), ← smul_sub]
        exact N.smul_mem _ (hwr i)
      have := N.add_mem (N.sub_mem e3 e1) (hN r _ e2)
      convert this using 1
      rw [smul_sub]
      abel
    have hrc : π r * π c = 1 := by
      rw [← map_mul, ← map_one π, hπeq]
      refine mem_colon.mpr fun m hm => ?_
      have := G (c ^ (n + 1) • m) (hN' _ m hm) m hm (c • m) (hN' c m hm) (by simp)
        (by rw [smul_smul, ← pow_succ, sub_self]; exact N.zero_mem)
      rw [sub_smul, one_smul, mul_smul, ← neg_sub]
      exact N.neg_mem this
    have hcr : π c * π r = 1 := by
      rw [← map_mul, ← map_one π, hπeq]
      refine mem_colon.mpr fun m hm => ?_
      obtain ⟨v, hv, hcv⟩ := hsurj c hc m hm
      have := G (c ^ n • m) (hN' _ m hm) v hv m hm
        (by rw [pow_succ, ← smul_smul, ← smul_sub]; exact hN _ _ hcv) (by simp)
      have h2 := hN c _ this
      rw [smul_sub] at h2
      rw [sub_smul, one_smul, mul_smul, ← neg_sub]
      refine N.neg_mem ?_
      convert N.sub_mem h2 hcv using 1
      abel
    exact ⟨⟨π c, π r, hcr, hrc⟩, rfl⟩
  -- Goldie: semiprime left Goldie with all regular elements units ⟹ semisimple
  have := hwf
  have hns := Goldie.isLeftNonsingular_of_semiprime hsemi inferInstance
  have hss : IsSemisimpleRing (R ⧸ I) := Goldie.isSemisimpleRing_of_forall_isUnit hsemi hns hdim
    (fun a ha => by
      obtain ⟨a, rfl⟩ := hπs a
      exact hunit a ha)
  exact (isArtinian_quotient_iff I).mpr inferInstance

/-- **Lenagan's lemma** (T. H. Lenagan, *Artinian ideals in Noetherian rings*, Proc. AMS 51
(1975); Ginn–Moss's Lemma 1, read on the left).  Let `R` be left Noetherian and `M` an
`(R, S)`-bimodule (two commuting actions) that is Noetherian over `R` and of finite length over
`S`.  Then for any sub-bimodules `N ≤ N'`, `R ⧸ (N : N')` is left Artinian.

Induction over the pair: if some sub-bimodule `P` lies strictly between, glue
`(N : P) (P : N') ⊆ (N : N')`; otherwise apply `isArtinian_colon_of_cover`. -/
theorem isArtinian_quotient_colon [IsNoetherianRing R] [IsNoetherian R M] [IsArtinian S M]
    [IsNoetherian S M] : ∀ (N' N : Submodule S M) (hN : IsBi R N), IsBi R N' → N ≤ N' →
      IsArtinian R (R ⧸ colon N N' hN) := by
  intro N'
  induction N' using WellFoundedLT.induction with
  | _ N' ihN' =>
  intro N
  induction N using WellFoundedGT.induction with
  | _ N ihN =>
  intro hN hN' hle
  by_cases heq : N = N'
  · subst heq
    have htop : colon N N hN = ⊤ := eq_top_iff.mpr fun r _ m hm => hN r m hm
    rw [htop]
    exact isArtinian_of_finite
  have hlt : N < N' := lt_of_le_of_ne hle heq
  by_cases hmid : ∃ P : Submodule S M, IsBi R P ∧ N < P ∧ P < N'
  · obtain ⟨P, hP, hNP, hPN'⟩ := hmid
    have h1 : IsArtinian R (R ⧸ colon P N' hP) := ihN P hNP hP hN' hPN'.le
    have h2 : IsArtinian R (R ⧸ colon N P hN) := ihN' P hPN' N hN hP hNP.le
    refine isArtinian_quotient_of_mul_mem (a := colon P N' hP) (b := colon N P hN)
      (fun r hr m hm => hNP.le (hr m hm)) (fun β hβ α hα m hm => ?_) h1 h2
    rw [mul_smul]
    exact hβ _ (hα m hm)
  · push Not at hmid
    refine isArtinian_colon_of_cover hN hN' hlt fun P hP hNP hPN' => ?_
    rcases hNP.lt_or_eq with h | h
    · rcases hPN'.lt_or_eq with h' | h'
      · exact absurd h' (hmid P hP h)
      · exact Or.inr h'
    · exact Or.inl h.symm

end Lenagan

/-! ### Assembly: the Ginn–Moss theorem -/

section Assembly

variable {B : Type u} [Ring B]

/-- **Ginn–Moss, the right-Artinian half** (left socle reading): a left and right Noetherian ring
whose left socle `K` is essential is right Artinian.

`r(K)` is nilpotent (Mewborn–Winton: each of its elements has essential left annihilator
`⊇ K`); Lenagan's lemma for the bimodule `_B K_B`, with `Bᵐᵒᵖ` acting on the right, makes
`B ⧸ r(K)` right Artinian; the `r(K)`-adic filtration finishes. -/
theorem isArtinianRing_op_of_isEssential_socle [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ]
    (hess : IsEssential (Ring.socle B)) : IsArtinianRing Bᵐᵒᵖ := by
  classical
  let T : TwoSidedIdeal B := (Ring.socle B).toTwoSided
  have : SMulCommClass Bᵐᵒᵖ B T := SMulCommClass.symm B Bᵐᵒᵖ T
  -- finiteness of `T` on both sides
  let f : T →ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op x.val
      map_add' := fun x y => rfl
      map_smul' := fun r x => by
        change MulOpposite.op ((x : B) * r.unop) = r * MulOpposite.op (x : B)
        rw [MulOpposite.op_mul, MulOpposite.op_unop] }
  have : IsNoetherian Bᵐᵒᵖ T := isNoetherian_of_injective f fun x y h =>
    Subtype.ext (MulOpposite.op_injective h)
  have : IsNoetherian B T := isNoetherian_of_injective T.subtype Subtype.val_injective
  let g : T →ₗ[B] ↥(Ring.socle B) :=
    { toFun := fun x => ⟨x.val, Ideal.mem_toTwoSided.mp x.property⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  have : IsArtinian B T := isArtinian_of_injective g fun x y h =>
    Subtype.ext (congrArg Subtype.val h :)
  -- Lenagan for `N = ⊥ ≤ N' = ⊤`
  have hbot : IsBi Bᵐᵒᵖ (⊥ : Submodule B T) := fun r m hm => by
    rw [Submodule.mem_bot] at hm ⊢
    rw [hm, smul_zero]
  have htop : IsBi Bᵐᵒᵖ (⊤ : Submodule B T) := fun _ _ _ => Submodule.mem_top
  have hArt := isArtinian_quotient_colon (R := Bᵐᵒᵖ) ⊤ ⊥ hbot htop bot_le
  set L' : Ideal Bᵐᵒᵖ := colon ⊥ ⊤ hbot with hL'
  -- the right annihilator `L` of the socle, nilpotent by Mewborn–Winton
  let L : Ideal B :=
    { carrier := {y | ∀ k ∈ Ring.socle B, k * y = 0}
      add_mem' := fun {a b} ha hb k hk => by rw [mul_add, ha k hk, hb k hk, add_zero]
      zero_mem' := fun k _ => mul_zero k
      smul_mem' := fun c y hy k hk => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hy _ (Ideal.IsTwoSided.mul_mem_of_left c hk) }
  have hLnil : IsNilpotent L := isNilpotent_of_forall_isEssential_leftAnnihilator
    (fun a ha r k hk => by rw [← mul_assoc, ha k hk, zero_mul])
    (fun a ha => IsEssential.mono (fun k hk => mem_leftAnnihilator_singleton.mpr (ha k hk)) hess)
  have hL'L : ∀ y ∈ L', y.unop ∈ L := fun y hy k hk => by
    have := hy ⟨k, Ideal.mem_toTwoSided.mpr hk⟩ Submodule.mem_top
    rw [Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  have hpow : ∀ j : ℕ, ∀ y ∈ L' ^ (j + 1), y.unop ∈ L ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro y hy
      rw [zero_add, Submodule.pow_one] at hy ⊢
      exact hL'L y hy
    | succ j ih =>
      intro y hy
      rw [Submodule.pow_succ] at hy
      rw [Submodule.pow_succ' (M := L) (Nat.succ_ne_zero _)]
      refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [MulOpposite.unop_mul]
        exact Submodule.mul_mem_mul (hL'L b hb) (ih a ha)
      · rw [MulOpposite.unop_add]
        exact Submodule.add_mem _ ha hb
  obtain ⟨n, hn⟩ := hLnil
  have hL'nil : IsNilpotent L' := by
    refine ⟨n + 1, ?_⟩
    rw [Submodule.zero_eq_bot, eq_bot_iff]
    intro y hy
    have h := hpow n y hy
    rw [Submodule.pow_succ, hn, Submodule.zero_eq_bot, Submodule.bot_mul, Submodule.mem_bot] at h
    rw [Submodule.mem_bot]
    exact MulOpposite.unop_injective h
  exact isArtinianRing_of_isNilpotent L' hL'nil hArt

/-- **The Ginn–Moss theorem** (left socle reading): a left and right Noetherian ring whose left
socle is essential is left and right Artinian.  Right Artinian is
`isArtinianRing_op_of_isEssential_socle`; then `B` is semiprimary, and Hopkins–Levitzki turns
left Noetherian into left Artinian. -/
theorem isArtinianRing_of_isEssential_socle [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ]
    (hess : IsEssential (Ring.socle B)) : IsArtinianRing B ∧ IsArtinianRing Bᵐᵒᵖ := by
  have hop := isArtinianRing_op_of_isEssential_socle hess
  have : IsSemiprimaryRing B := (TauCeti.isSemiprimaryRing_mulOpposite_iff B).mp inferInstance
  exact ⟨IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance, hop⟩

end Assembly

end GinnMoss

end DartLean
