module

public import DartLean.Slop.Localization.PrimeGoldieFractionalQuotient
public import DartLean.Slop.NCAdicCompletion.Op
public import DartLean.Slop.FPF.FPFSemiprimeGoldie
public import DartLean.Slop.RingTheorems.T_263
public import DartLean.Slop.RingTheorems.T_274
public import DartLean.Slop.FPF.FPFNoetherianPrimeInvertible
public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.RingTheorems.T_609
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.RingTheorems.T_59
public import DartLean.Slop.RingTheorems.T_61
public import DartLean.Slop.RingTheorems.T_100227
public import DartLean.Slop.RingTheorems.T_100522
public import DartLean.Slop.RingProperties.P_70.Meta

@[expose] public section

/-! # Right hereditary right FPF rings: prime factor rings are right Artinian

A **right hereditary, right FPF ring is left Noetherian** (`P_64_left`).  No published source
for the general statement is known: Faith–Page, *FPF Ring Theory: Faithful Modules and
Generators of Mod-R*, LMS Lecture Note Series 88 (1984), gives the two-sided Noetherian case
(Thm 4.6) and the Cohen property case (Cor 4.18B–D, `R / P` right Artinian for every prime
`P ≠ 0`, which is what is proved here), and Beauregard (Proc. AMS 102 (1988), Cor 13) has the
right PID case.

## Proof outline

The reduction (`P_64_left`): `R` is semiprime (`T_609`, Faith–Page 3.3) and right Noetherian
(`T_100522`, `T_100227`), hence a finite product of directly irreducible factors, which are prime
(Faith–Page 3.4(1)) and again right hereditary and right FPF.  For prime `R` the ring is Goldie
on both sides, left semihereditary and right bounded, and the missing step
is that **every nonzero prime factor ring `A = R / P` is right Artinian**
(`isArtinian_quotient_of_prime`), worked at `V = P / P²`:

1. `one_mem_of_fg_le_smul`: a nonzero f.g. left ideal `M` with `M ⊆ P M` forces
   `P = R`.  Right FPF applied to the right ideal `c·*L ∩ R` gives `1 ∈ L·*L`.
2. *Regular elements act bijectively on `V`* (`exists_sub_rmul_mem`, `isUnit_lamBar`):
   `cR + P` is projective, so `R ⊕ P ≅ (cR + P) ⊕ P`; a surjective endomorphism of the
   Noetherian module `R/P ⊕ P/P²` is injective, giving `P = cP + P²`.  Thus the classical right
   quotient ring `S` of `A` (simple Artinian, Goldie) acts on `V`.
3. *Finite length over `S`* (`isArtinian_V`): otherwise `S² ↪ V` (`exists_injective_prod`), and
   the relation module of two lifts in `R²` is a nonzero f.g. direct summand `X` with `X ⊆ P X`,
   contradicting `one_mem_of_fg_le_smul` (`false_of_pair`).
4. *Lenagan's theorem* (T. H. Lenagan, *Artinian ideals in Noetherian rings*, Proc. AMS 51 (1975)
   499–500), in Morita form: `E = End(V_R)` is left Artinian (a finite length left `S`-module),
   right Noetherian (`P` projective, `isNoetherianRing_end_op`), hence right Artinian
   (Hopkins–Levitzki), so `V` is right Artinian (`P` generates by right FPF,
   `isArtinian_V_of_end`), and so is `R / P` (`isArtinian_quotient_of_V`).

Then every nonzero factor ring is right Artinian (`isArtinian_quotient_of_ne_bot`, products of
primes), and right boundedness plus fractional duality give ACC on left ideals
(`P_64_left_of_prime`).
-/

namespace DartLean.RightHereditaryFPF

open MulOpposite OreLocalization PrimeHereditaryFPF

universe u

variable {R : Type u} [Ring R]

/-- A nonzero two-sided ideal of a prime right Noetherian ring contains a regular element. -/
theorem exists_reg [IsNoetherianRing Rᵐᵒᵖ] {I : Ideal R} [I.IsTwoSided] (hp : P_9 R)
    (hI : I ≠ ⊥) : ∃ c ∈ I, c ∈ nonZeroDivisors R := by
  let J := NCAdicCompletion.opIdeal I
  have hJ : J ≠ ⊥ := by
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact (Submodule.ne_bot_iff J).mpr ⟨op x, hx, fun h => hn (op_injective h)⟩
  have hpo := P_9.symmetric hp
  obtain ⟨d, hdJ, hd⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    (Goldie.semiprime_of_prime hpo) inferInstance
    (Goldie.isEssential_of_prime hpo (fun _ hx t => J.mul_mem_right t hx) hJ)
  exact ⟨d.unop, hdJ, DartLean.unop_mem_nonZeroDivisors hd⟩

/-- The left ideal `Σ_{t ∈ F} M t`. -/
def rightTranslates (M : Ideal R) (F : Finset R) : Ideal R :=
  F.sup fun t => Submodule.map (LinearMap.mulRight R t) M

theorem mul_mem_rightTranslates {M : Ideal R} {F : Finset R} {m t : R} (hm : m ∈ M) (ht : t ∈ F) :
    m * t ∈ rightTranslates M F :=
  Finset.le_sup (f := fun t => Submodule.map (LinearMap.mulRight R t) M) ht ⟨m, hm, rfl⟩

theorem rightTranslates_mono (M : Ideal R) {F G : Finset R} (h : F ⊆ G) :
    rightTranslates M F ≤ rightTranslates M G :=
  Finset.sup_mono h

theorem rightTranslates_fg {M : Ideal R} (hM : M.FG) (F : Finset R) : (rightTranslates M F).FG :=
  Submodule.fg_finset_sup _ _ fun _ _ => Submodule.FG.map _ hM

theorem rightTranslates_le_smul {M P : Ideal R} (hle : M ≤ P • M) (F : Finset R) :
    rightTranslates M F ≤ P • rightTranslates M F := by
  refine Finset.sup_le fun t ht => ?_
  calc Submodule.map (LinearMap.mulRight R t) M ≤ Submodule.map (LinearMap.mulRight R t) (P • M) := Submodule.map_mono hle
    _ = P • Submodule.map (LinearMap.mulRight R t) M := Submodule.map_smul'' _ _ _
    _ ≤ P • rightTranslates M F := Submodule.smul_mono le_rfl
        (Finset.le_sup (f := fun t => Submodule.map (LinearMap.mulRight R t) M) ht)

theorem exists_mem_rightTranslates {M : Ideal R} {x : R}
    (hx : x ∈ Ideal.span {y | ∃ m ∈ M, ∃ r : R, y = m * r}) :
    ∃ F : Finset R, x ∈ rightTranslates M F := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, hm, r, rfl⟩ := hy
    exact ⟨{r}, mul_mem_rightTranslates hm (Finset.mem_singleton_self r)⟩
  | zero => exact ⟨∅, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨G, hG⟩ := hy
    exact ⟨F ∪ G, Submodule.add_mem _ (rightTranslates_mono M Finset.subset_union_left hF)
      (rightTranslates_mono M Finset.subset_union_right hG)⟩
  | smul a x _ hx =>
    obtain ⟨F, hF⟩ := hx
    exact ⟨F, Submodule.smul_mem _ a hF⟩

section Trace

variable [OreSet (nonZeroDivisors R)] [IsNoetherianRing Rᵐᵒᵖ]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* Q)

/-- **Finitely generated left ideals are generators** (dual form).  If a projective left ideal
`L` contains a regular element and `L ⊆ P L` for a two-sided ideal `P`, then `P = R`.  Right FPF
applied to the right ideal `c·*L ∩ R` gives `1 ∈ L·*L` with `*L = {q | L q ⊆ R}`. -/
theorem one_mem_of_le_smul (hp : P_9 R) (hf : P_79.{u}.right R)
    {L : Ideal R} [Module.Projective R L] {c : R} (hcL : c ∈ L) (hc : c ∈ nonZeroDivisors R)
    {P : Ideal R} [P.IsTwoSided] (hle : L ≤ P • L) : (1 : R) ∈ P := by
  have hsemi := Goldie.semiprime_of_prime hp
  have hu := GoldieQuotient.isUnit_ι (⟨c, hc⟩ : nonZeroDivisors R)
  let J := rightDualAt c hc L
  have hcJ : op c ∈ J := span_le_rightDualAt c hc L (Ideal.mem_span_singleton_self _)
  have htr := FPFNoetherianPrime.exists_trace_rightIdeal hf hsemi J hcJ hc
  let K : AddSubgroup Q := P.toAddSubgroup.map (ι : R →+* Q).toAddMonoidHom
  have key (ℓ : R) (hℓ : ℓ ∈ P • L) (n : Q) (hn : ∀ x ∈ L, ι x * n ∈ Set.range ι) :
      ι ℓ * n ∈ K := by
    refine Submodule.smul_induction_on (p := fun ℓ => ι ℓ * n ∈ K) hℓ ?_ ?_
    · intro a ha b hb
      obtain ⟨r, hr⟩ := hn b hb
      exact ⟨a * r, P.mul_mem_right r ha, by
        change ι (a * r) = ι (a • b) * n
        rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hr]⟩
    · intro x y hx hy
      simp only [map_add, add_mul]
      exact K.add_mem hx hy
  have hle' : AddSubgroup.closure {z : Q | ∃ p : Q,
      (∀ y : Rᵐᵒᵖ, y ∈ J → p * ι y.unop ∈ Set.range ι) ∧ ∃ y ∈ J, z = p * ι y.unop} ≤ K := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨p, hp, y, hy, rfl⟩
    obtain ⟨ℓ, hℓL, hℓ⟩ := exists_leftIdeal_of_mul_mem hcL hc (p := p * ι c) fun q hq => by
      obtain ⟨z, hz⟩ := hq ⟨c, hcL⟩
      have hzJ : op z ∈ J := fun x hx => by
        rw [unop_op, hz, mul_assoc, ← mul_assoc (↑hu.unit⁻¹ : Q), IsUnit.val_inv_mul, one_mul]
        exact hq ⟨x, hx⟩
      obtain ⟨w, hw⟩ := hp (op z) hzJ
      exact ⟨w, by rw [hw, unop_op, hz, mul_assoc]⟩
    have he : p * ι y.unop = ι ℓ * (↑hu.unit⁻¹ * ι y.unop) := by
      rw [hℓ, mul_assoc, ← mul_assoc (ι c), IsUnit.mul_val_inv, one_mul]
    rw [he]
    exact key ℓ (hle hℓL) _ fun x hx => by
      have := hy x hx
      rwa [mul_assoc] at this
  obtain ⟨a, ha, h1⟩ := hle' htr
  have : a = 1 := GoldieQuotient.ι_injective (h1.trans (map_one _).symm)
  exact this ▸ ha

/-- A nonzero finitely generated left ideal `M` with
`M ⊆ P M` forces `P = R`. -/
theorem one_mem_of_fg_le_smul (hp : P_9 R) (hf : P_79.{u}.right R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L)
    {M : Ideal R} (hMfg : M.FG) (hM0 : M ≠ ⊥) {P : Ideal R} [P.IsTwoSided] (hle : M ≤ P • M) :
    (1 : R) ∈ P := by
  let G : Set R := {y | ∃ m ∈ M, ∃ r : R, y = m * r}
  have : (Ideal.span G).IsTwoSided := Lenagan.isTwoSided_span fun g hg s => by
    obtain ⟨m, hm, r, rfl⟩ := hg
    exact ⟨m, hm, r * s, by rw [mul_assoc]⟩
  have hT : Ideal.span G ≠ ⊥ := by
    obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
    exact (Submodule.ne_bot_iff _).mpr ⟨m, Ideal.subset_span ⟨m, hm, 1, (mul_one m).symm⟩, hm0⟩
  obtain ⟨c, hcT, hc⟩ := exists_reg hp hT
  obtain ⟨F, hcF⟩ := exists_mem_rightTranslates hcT
  have := hproj _ (rightTranslates_fg hMfg F)
  exact one_mem_of_le_smul hp hf hcF hc (rightTranslates_le_smul hle F)

omit [IsNoetherianRing Rᵐᵒᵖ] in
/-- Over a semisimple classical left quotient ring, any two elements of `R` satisfy a nontrivial
left linear relation (`Q² ↪ Q` is impossible by the rank condition). -/
theorem exists_relation [Nontrivial R] [IsSemisimpleRing Q] (p₁ p₂ : R) :
    ∃ f g : R, (f ≠ 0 ∨ g ≠ 0) ∧ f * p₁ + g * p₂ = 0 := by
  let F : (Fin 2 → Q) →ₗ[Q] (Fin 1 → Q) :=
    { toFun := fun v _ => v 0 * ι p₁ + v 1 * ι p₂
      map_add' := fun v w => by
        funext
        simp only [Pi.add_apply, add_mul]
        abel
      map_smul' := fun a v => by
        funext
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc] }
  have : IsNoetherianRing Q := inferInstance
  have : Nontrivial Q := GoldieQuotient.ι_injective.nontrivial
  have hni : ¬ Function.Injective F := fun h => by
    have := le_of_fin_injective Q F h
    omega
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨v, hv, hv0⟩ := hni
  have hrel : v 0 * ι p₁ + v 1 * ι p₂ = 0 := congrFun hv 0
  obtain ⟨r₀, s₀, h₀⟩ := GoldieQuotient.exists_mul_eq (v 0)
  obtain ⟨r₁, s₁, h₁⟩ := GoldieQuotient.exists_mul_eq (ι (s₀ : R) * v 1)
  have hu₀ := GoldieQuotient.isUnit_ι s₀
  have hu₁ := GoldieQuotient.isUnit_ι s₁
  refine ⟨s₁ * r₀, r₁, ?_, GoldieQuotient.ι_injective ?_⟩
  · by_contra hc
    push Not at hc
    apply hv0
    funext i
    fin_cases i
    · have : ι (s₁ : R) * (ι (s₀ : R) * v 0) = 0 := by
        rw [h₀, ← map_mul, hc.1, map_zero]
      exact hu₀.mul_right_eq_zero.mp (hu₁.mul_right_eq_zero.mp this)
    · have : ι (s₁ : R) * (ι (s₀ : R) * v 1) = 0 := by rw [h₁, hc.2, map_zero]
      exact hu₀.mul_right_eq_zero.mp (hu₁.mul_right_eq_zero.mp this)
  · rw [map_add, map_mul, map_mul, map_mul, ← h₀, ← h₁, map_zero]
    simp only [mul_assoc, ← mul_add, hrel, mul_zero]

/-- **No free pair**.  If `P ≠ R` is a two-sided ideal, there are no `p₁, p₂`
whose left relations `f p₁ + g p₂ = 0` all have `f, g ∈ P`: the relation module `X ⊆ R²` is a
finitely generated direct summand (the left ideal `R p₁ + R p₂` is projective) with `X ⊆ P X`,
and it is nonzero (`exists_relation`); a coordinate projection contradicts
`one_mem_of_fg_le_smul`. -/
theorem false_of_pair (hp : P_9 R) (hf : P_79.{u}.right R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L) [IsSemisimpleRing Q]
    {P : Ideal R} [P.IsTwoSided] (hP : (1 : R) ∉ P) (p₁ p₂ : R)
    (h : ∀ f g : R, f * p₁ + g * p₂ = 0 → f ∈ P ∧ g ∈ P) : False := by
  classical
  have : Nontrivial R := ⟨⟨1, 0, fun h => hP (h ▸ P.zero_mem)⟩⟩
  let φ : (R × R) →ₗ[R] R := (LinearMap.mulRight R p₁).coprod (LinearMap.mulRight R p₂)
  have hφ (z : R × R) : φ z = z.1 * p₁ + z.2 * p₂ := rfl
  have hLfg : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]
    exact Submodule.FG.map _ (Module.Finite.fg_top)
  have := hproj _ hLfg
  let φ' := φ.rangeRestrict
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ' LinearMap.id φ.surjective_rangeRestrict
  let π : (R × R) →ₗ[R] (R × R) := LinearMap.id - σ ∘ₗ φ'
  let X := LinearMap.ker φ
  have hσφ (z : R × R) : φ (σ (φ' z)) = φ z := by
    have := congrArg Subtype.val (LinearMap.congr_fun hσ (φ' z))
    simpa [φ'] using this
  have hπX (z : R × R) : π z ∈ X := by
    change φ (z - σ (φ' z)) = 0
    rw [map_sub, hσφ, sub_self]
  have hπid (z : R × R) (hz : z ∈ X) : π z = z := by
    have : φ' z = 0 := Subtype.ext (LinearMap.mem_ker.mp hz)
    change z - σ (φ' z) = z
    rw [this, map_zero, sub_zero]
  have hXle : X ≤ P • X := by
    intro z hz
    obtain ⟨h1, h2⟩ := h z.1 z.2 (by rw [← hφ]; exact hz)
    have hz' : z = z.1 • ((1 : R), (0 : R)) + z.2 • ((0 : R), (1 : R)) := by
      ext <;> simp
    rw [← hπid z hz, hz', map_add, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul h1 (hπX _))
      (Submodule.smul_mem_smul h2 (hπX _))
  have hXfg : X.FG := by
    have : X = LinearMap.range π := le_antisymm (fun z hz => ⟨z, hπid z hz⟩)
      (by rintro _ ⟨z, rfl⟩; exact hπX z)
    rw [this, LinearMap.range_eq_map]
    exact Submodule.FG.map _ (Module.Finite.fg_top)
  obtain ⟨f, g, hfg, hrel⟩ := exists_relation (R := R) p₁ p₂
  have hmem : (f, g) ∈ X := hrel
  have key (κ : (R × R) →ₗ[R] R) (hκ : κ (f, g) ≠ 0) : False := by
    let M := X.map κ
    refine hP (one_mem_of_fg_le_smul hp hf hproj (hXfg.map κ) (M := M) ?_ ?_)
    · exact (Submodule.ne_bot_iff _).mpr ⟨κ (f, g), ⟨(f, g), hmem, rfl⟩, hκ⟩
    · calc M ≤ (P • X).map κ := Submodule.map_mono hXle
        _ = P • M := Submodule.map_smul'' _ _ _
  rcases hfg with hf0 | hg0
  · exact key (LinearMap.fst R R R) hf0
  · exact key (LinearMap.snd R R R) hg0

end Trace

/-! ## The bimodule `V = P / P²` -/

section Bimodule

variable (P : Ideal R) [P.IsTwoSided]

/-- `P` as a right ideal (a left ideal of `Rᵐᵒᵖ`). -/
abbrev PO : Ideal Rᵐᵒᵖ := NCAdicCompletion.opIdeal P

/-- `P²` inside `P`, as right modules. -/
abbrev Nsq : Submodule Rᵐᵒᵖ (PO P) := PO P • ⊤

/-- The right `R`-module `V = P / P²`. -/
abbrev V := PO P ⧸ Nsq P

/-- Left multiplication by `r` on `P`, a right-linear map. -/
def rmul (r : R) : PO P →ₗ[Rᵐᵒᵖ] PO P :=
  (LinearMap.mulRight Rᵐᵒᵖ (op r)).restrict fun y (hy : y.unop ∈ P) =>
    show r * y.unop ∈ P from P.mul_mem_left r hy

@[simp] theorem rmul_apply (r : R) (y : PO P) : ((rmul P r y : PO P) : Rᵐᵒᵖ) = y * op r := rfl

theorem rmul_le (r : R) : Nsq P ≤ (Nsq P).comap (rmul P r) := by
  intro y hy
  refine Submodule.smul_induction_on (p := fun y => y ∈ (Nsq P).comap (rmul P r)) hy ?_ ?_
  · intro a ha b _
    change rmul P r (a • b) ∈ Nsq P
    have : rmul P r (a • b) = a • rmul P r b := map_smul _ _ _
    rw [this]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · intro x y hx hy
    exact Submodule.add_mem _ hx hy

/-- The left action of `r ∈ R` on `V = P / P²`. -/
def lam (r : R) : Module.End Rᵐᵒᵖ (V P) := (Nsq P).mapQ (Nsq P) (rmul P r) (rmul_le P r)

theorem lam_mk (r : R) (y : PO P) :
    lam P r (Submodule.Quotient.mk y) = Submodule.Quotient.mk (rmul P r y) := rfl

/-- `P` kills `V`. -/
theorem smul_V_eq_zero {a : Rᵐᵒᵖ} (ha : a ∈ PO P) (v : V P) : a • v = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

/-- **Regular elements act onto `P / P²`**: if `c` is left regular modulo `P`, then `P = cP + P²`.
The right ideal `I = cR + P` is projective, so `R ⊕ P ≅ I ⊕ P` (the kernel of
`(r, s) ↦ c r + s` is `{(r, -c r) : r ∈ P} ≅ P`); the induced surjective endomorphism of the
Noetherian module `R/P ⊕ P/P²` is injective, which gives `P ⊆ IP = cP + P²`. -/
theorem exists_sub_rmul_mem [IsNoetherianRing Rᵐᵒᵖ]
    (hher : ∀ J : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ J)
    {c : R} (hc : ∀ x, c * x ∈ P → x ∈ P) (y : PO P) :
    ∃ r : PO P, y - rmul P c r ∈ Nsq P := by
  classical
  let M := Rᵐᵒᵖ × PO P
  let ψ : M →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := (LinearMap.mulRight Rᵐᵒᵖ (op c)).coprod (PO P).subtype
  have hψ (m : M) : ψ m = m.1 * op c + m.2 := rfl
  have hker (m : M) (hm : ψ m = 0) : m.1 ∈ PO P := by
    have h1 : m.1 * op c = -(m.2 : Rᵐᵒᵖ) := eq_neg_of_add_eq_zero_left hm
    apply hc
    have : (m.1 * op c).unop ∈ P := by rw [h1]; exact (PO P).neg_mem m.2.property
    simpa using this
  have := hher (LinearMap.range ψ)
  let ψ' := ψ.rangeRestrict
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property ψ' LinearMap.id ψ.surjective_rangeRestrict
  have hσψ (m : M) : ψ (σ (ψ' m)) = ψ m := by
    have := congrArg Subtype.val (LinearMap.congr_fun hσ (ψ' m))
    simpa [ψ'] using this
  have hkσ (m : M) : (m - σ (ψ' m)).1 ∈ PO P := hker _ (by rw [map_sub, hσψ, sub_self])
  -- `τ m = fst (m - σ ψ m)`, the coordinate of the kernel component.
  let τ₀ : M →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := LinearMap.fst Rᵐᵒᵖ Rᵐᵒᵖ (PO P) ∘ₗ (LinearMap.id - σ ∘ₗ ψ')
  let τ : M →ₗ[Rᵐᵒᵖ] PO P := τ₀.codRestrict (PO P) hkσ
  let Γ : M →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ PO P) × V P :=
    LinearMap.prod ((PO P).mkQ ∘ₗ LinearMap.fst Rᵐᵒᵖ Rᵐᵒᵖ (PO P)) ((Nsq P).mkQ ∘ₗ τ)
  let κ : M →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ PO P) × V P := LinearMap.prodMap (PO P).mkQ (Nsq P).mkQ
  have hκ : Function.Surjective κ := fun z => by
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ z.1
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ z.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  have hfst (m : M) : (σ (ψ' m)).1 - m.1 ∈ PO P := by
    have := (PO P).neg_mem (hkσ m)
    rwa [Prod.fst_sub, neg_sub] at this
  have hΓ : Function.Surjective Γ := by
    rintro ⟨z, w⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨yy, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    let k : M := ((yy : Rᵐᵒᵖ), -rmul P c yy)
    have hk : ψ' k = 0 := Subtype.ext (by
      change (yy : Rᵐᵒᵖ) * op c + ((-rmul P c yy : PO P) : Rᵐᵒᵖ) = 0
      simp)
    refine ⟨σ (ψ' (a, 0)) + k, Prod.ext ?_ ?_⟩
    · change Submodule.Quotient.mk ((σ (ψ' (a, 0))).1 + (yy : Rᵐᵒᵖ)) = Submodule.Quotient.mk a
      rw [Submodule.Quotient.eq]
      have h1 := hfst (a, 0)
      have : (σ (ψ' (a, 0))).1 + (yy : Rᵐᵒᵖ) - a = ((σ (ψ' (a, 0))).1 - a) + yy := by abel
      rw [this]
      exact (PO P).add_mem h1 yy.property
    · change Submodule.Quotient.mk (τ (σ (ψ' (a, 0)) + k)) = Submodule.Quotient.mk yy
      congr 1
      apply Subtype.ext
      change ((σ (ψ' (a, 0)) + k) - σ (ψ' (σ (ψ' (a, 0)) + k))).1 = yy
      have hψσ : ψ' (σ (ψ' (a, 0))) = ψ' (a, 0) := LinearMap.congr_fun hσ _
      rw [map_add, hk, add_zero, hψσ, add_sub_cancel_left]
  -- `Γ` kills `P • M`, hence `ker κ`.
  have hY (a : Rᵐᵒᵖ) (ha : a ∈ PO P) (z : (Rᵐᵒᵖ ⧸ PO P) × V P) : a • z = 0 := by
    refine Prod.ext ?_ (smul_V_eq_zero P ha z.2)
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ z.1
    change a • z.1 = 0
    rw [← hb, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact (PO P).mul_mem_right b ha
  have hkerκ : LinearMap.ker κ ≤ LinearMap.ker Γ := by
    rintro ⟨r, s⟩ hm
    have hr : r ∈ PO P := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hm)
    have hs : s ∈ Nsq P := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hm)
    have hsplit : ((r, s) : M) = r • ((1 : Rᵐᵒᵖ), (0 : PO P)) + LinearMap.inr Rᵐᵒᵖ Rᵐᵒᵖ (PO P) s := by
      ext <;> simp
    rw [LinearMap.mem_ker, hsplit, map_add, map_smul, hY r hr, zero_add]
    have : ∀ t ∈ Nsq P, Γ (LinearMap.inr Rᵐᵒᵖ Rᵐᵒᵖ (PO P) t) = 0 := by
      intro t ht
      refine Submodule.smul_induction_on (p := fun t => Γ (LinearMap.inr Rᵐᵒᵖ Rᵐᵒᵖ (PO P) t) = 0)
        ht ?_ ?_
      · intro a ha b _
        rw [map_smul, map_smul, hY a ha]
      · intro x y hx hy
        rw [map_add, map_add, hx, hy, add_zero]
    exact this s hs
  -- the induced surjective endomorphism of `Y` is injective.
  let e := κ.quotKerEquivOfSurjective hκ
  let g := (LinearMap.ker κ).liftQ Γ hkerκ ∘ₗ e.symm.toLinearMap
  have hgκ (m : M) : g (κ m) = Γ m := by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have : e.symm (κ m) = Submodule.Quotient.mk m := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this, Submodule.liftQ_apply]
  have hg : Function.Surjective g := fun z => by
    obtain ⟨m, rfl⟩ := hΓ z
    exact ⟨κ m, hgκ m⟩
  have hginj := IsNoetherian.injective_of_surjective_endomorphism g hg
  -- apply to `m = σ (ψ (0, y))`.
  let m : M := σ (ψ' (0, y))
  have hψσ : ψ' m = ψ' (0, y) := LinearMap.congr_fun hσ _
  have hΓm : Γ m = 0 := by
    refine Prod.ext ?_ ?_
    · change Submodule.Quotient.mk m.1 = 0
      rw [Submodule.Quotient.mk_eq_zero]
      simpa using hfst ((0 : Rᵐᵒᵖ), y)
    · change Submodule.Quotient.mk (τ m) = 0
      have : τ m = 0 := Subtype.ext (by
        change (m - σ (ψ' m)).1 = 0
        rw [hψσ, sub_self]; rfl)
      rw [this, Submodule.Quotient.mk_zero]
  have hκm : κ m = 0 := hginj (by rw [hgκ, hΓm, map_zero])
  have hs : m.2 ∈ Nsq P := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hκm)
  have hr : m.1 ∈ PO P := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hκm)
  refine ⟨⟨m.1, hr⟩, ?_⟩
  have hy : (y : Rᵐᵒᵖ) = m.1 * op c + m.2 := by
    have h := hσψ ((0 : Rᵐᵒᵖ), y)
    rw [hψ, hψ] at h
    change (σ (ψ' (0, y))).1 * op c + (σ (ψ' (0, y))).2 = _ at h
    rw [h]
    simp
  have : y - rmul P c ⟨m.1, hr⟩ = m.2 := Subtype.ext (by
    rw [Submodule.coe_sub, rmul_apply, hy]
    abel)
  rw [this]
  exact hs

/-- `r ↦ (left multiplication by r on P/P²)` is a ring homomorphism. -/
def lamHom : R →+* Module.End Rᵐᵒᵖ (V P) where
  toFun := lam P
  map_one' := by
    ext y
    change (Nsq P).mkQ (rmul P 1 y) = (Nsq P).mkQ y
    congr 1
    exact Subtype.ext (by rw [rmul_apply, op_one, mul_one])
  map_mul' r s := by
    ext y
    change (Nsq P).mkQ (rmul P (r * s) y) = (Nsq P).mkQ (rmul P r (rmul P s y))
    congr 1
    exact Subtype.ext (by simp [mul_assoc])
  map_zero' := by
    ext y
    change (Nsq P).mkQ (rmul P 0 y) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have : rmul P 0 y = 0 := Subtype.ext (by simp)
    rw [this]
    exact Submodule.zero_mem _
  map_add' r s := by
    ext y
    change (Nsq P).mkQ (rmul P (r + s) y) =
      (Nsq P).mkQ (rmul P r y) + (Nsq P).mkQ (rmul P s y)
    rw [← map_add]
    congr 1
    exact Subtype.ext (by simp [mul_add])

theorem lamHom_apply (r : R) : lamHom P r = lam P r := rfl

theorem lam_eq_zero {r : R} (hr : r ∈ P) : lam P r = 0 := by
  ext y
  change (Nsq P).mkQ (rmul P r y) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have : rmul P r y = y • (⟨op r, hr⟩ : PO P) := Subtype.ext rfl
  rw [this]
  exact Submodule.smul_mem_smul y.property Submodule.mem_top

/-- The left action of `R ⧸ P` on `V`. -/
def lamBar : R ⧸ P →+* Module.End Rᵐᵒᵖ (V P) :=
  Ideal.Quotient.lift P (lamHom P) fun _ hr => lam_eq_zero P hr

theorem lamBar_mk (r : R) : lamBar P (Ideal.Quotient.mk P r) = lam P r := rfl

/-- **Regular elements act bijectively on `P / P²`**. -/
theorem isUnit_lamBar [IsNoetherianRing Rᵐᵒᵖ]
    (hher : ∀ J : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ J) {a : R ⧸ P}
    (ha : a ∈ nonZeroDivisors (R ⧸ P)) : IsUnit (lamBar P a) := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hc (x : R) (hx : c * x ∈ P) : x ∈ P := by
    have : Ideal.Quotient.mk P c * Ideal.Quotient.mk P x = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff.mp ha).1 _ this)
  have hsurj : Function.Surjective (lam P c) := by
    intro v
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨r, hr⟩ := exists_sub_rmul_mem P hher hc y
    refine ⟨Submodule.Quotient.mk r, ?_⟩
    rw [lam_mk, Submodule.Quotient.eq]
    have := (Nsq P).neg_mem hr
    rwa [neg_sub] at this
  rw [lamBar_mk, Module.End.isUnit_iff]
  exact ⟨IsNoetherian.injective_of_surjective_endomorphism _ hsurj, hsurj⟩

end Bimodule

/-! ## Simple Artinian rings: non-Artinian modules contain a free module of rank two -/

theorem exists_injective_prod {S W : Type u} [Ring S] [IsSimpleRing S] [IsArtinianRing S]
    [AddCommGroup W] [Module S W] (h : ¬ IsArtinian S W) :
    ∃ θ : S × S →ₗ[S] W, Function.Injective θ := by
  classical
  have : Nontrivial W := by
    by_contra hW
    rw [not_nontrivial_iff_subsingleton] at hW
    exact h inferInstance
  obtain ⟨ι, _, E, hE, ⟨e⟩⟩ := (IsSimpleRing.isIsotypic S W).linearEquiv_finsupp
  by_cases hι : Finite ι
  · exfalso
    have : Fintype ι := Fintype.ofFinite ι
    exact h ((e.trans (Finsupp.linearEquivFunOnFinite S E ι)).isArtinian_iff.mpr inferInstance)
  · rw [not_finite_iff_infinite] at hι
    have hS : IsIsotypicOfType S S E := fun m _ =>
      IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule S m E
    obtain ⟨n, ⟨eS⟩⟩ := hS.linearEquiv_fun
    let j : Fin n ⊕ Fin n ↪ ι :=
      (finSumFinEquiv.toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding ι)
    let θ : S × S →ₗ[S] W :=
      e.symm.toLinearMap ∘ₗ Finsupp.lmapDomain E S j ∘ₗ
        (Finsupp.linearEquivFunOnFinite S E (Fin n ⊕ Fin n)).symm.toLinearMap ∘ₗ
        (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) S E).symm.toLinearMap ∘ₗ
        (eS.prodCongr eS).toLinearMap
    refine ⟨θ, ?_⟩
    simp only [θ, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
    exact e.symm.injective.comp ((Finsupp.mapDomain_injective j.injective).comp
      ((LinearEquiv.injective _).comp ((LinearEquiv.injective _).comp (LinearEquiv.injective _))))

/-! ## Finite length of `P / P²` over the quotient ring of `R ⧸ P` -/

section Length

variable [OreSet (nonZeroDivisors R)] [IsNoetherianRing Rᵐᵒᵖ]

local notation "Q" => OreLocalization (nonZeroDivisors R) R

/-- **Finite length of `P / P²`**: if a simple Artinian ring `S` acts on `V = P / P²` extending
the left action of `R` through a map `α : R → S` with kernel inside `P`, then `V` is an Artinian
`S`-module.  Otherwise `S² ↪ V`, and the images of `(1,0), (0,1)` give `p₁, p₂ ∈ P` all of whose
left relations lie in `P`, contradicting `false_of_pair`. -/
theorem isArtinian_V (hp : P_9 R) (hf : P_79.{u}.right R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L) [IsSemisimpleRing Q]
    (P : Ideal R) [P.IsTwoSided] (hP : (1 : R) ∉ P)
    {S : Type u} [Ring S] [IsSimpleRing S] [IsArtinianRing S] [Module S (V P)]
    (α : R →+* S) (hα : ∀ r, α r = 0 → r ∈ P) (hαV : ∀ r (v : V P), α r • v = lam P r v) :
    IsArtinian S (V P) := by
  by_contra h
  obtain ⟨θ, hθ⟩ := exists_injective_prod h
  obtain ⟨y₁, hy₁⟩ := Submodule.Quotient.mk_surjective _ (θ (1, 0))
  obtain ⟨y₂, hy₂⟩ := Submodule.Quotient.mk_surjective _ (θ (0, 1))
  refine false_of_pair hp hf hproj hP (y₁ : Rᵐᵒᵖ).unop (y₂ : Rᵐᵒᵖ).unop fun f g hfg => ?_
  have hsplit : ((α f, α g) : S × S) = α f • ((1 : S), (0 : S)) + α g • ((0 : S), (1 : S)) := by
    ext <;> simp
  have h0 : θ (α f, α g) = θ 0 := by
    rw [hsplit, map_add, map_smul, map_smul, ← hy₁, ← hy₂, hαV, hαV, lam_mk, lam_mk,
      ← Submodule.Quotient.mk_add, map_zero, ← Submodule.Quotient.mk_zero (p := Nsq P)]
    congr 1
    apply Subtype.ext
    simp only [Submodule.coe_add, rmul_apply, ZeroMemClass.coe_zero]
    apply unop_injective
    simpa using hfg
  have h1 := congrArg Prod.fst (hθ h0)
  have h2 := congrArg Prod.snd (hθ h0)
  exact ⟨hα f h1, hα g h2⟩

end Length

/-! ## The endomorphism ring of `P / P²` (Lenagan's theorem, Morita form)

`E = End(V_R)`.  The simple Artinian ring `S` acts on the left of `V`, so `E` is a finite length
left `S`-module, hence left Artinian; `V` is a projective generator over `R ⧸ P` (`P` is projective,
and a generator by right FPF), so right ideals of `E` and submodules of `V` correspond, `E` is
right Noetherian, then right Artinian (Hopkins–Levitzki through semiprimary rings), and so is `V`.
-/

section EndRing

variable (P : Ideal R) [P.IsTwoSided] [IsNoetherianRing Rᵐᵒᵖ]

/-- `E` is left Artinian when a left Artinian action of some ring `S` on `V` factors through `E`. -/
theorem isArtinianRing_end {S : Type u} [Ring S] [Module S (V P)] [IsArtinian S (V P)]
    (μ : S →+* Module.End Rᵐᵒᵖ (V P)) (hμ : ∀ s v, s • v = μ s v) :
    IsArtinianRing (Module.End Rᵐᵒᵖ (V P)) := by
  let E := Module.End Rᵐᵒᵖ (V P)
  let : Module S E := Module.compHom E μ
  have : IsScalarTower S E E := ⟨fun s f g => by
    change μ s * f * g = μ s * (f * g)
    exact mul_assoc _ _ _⟩
  obtain ⟨n, gen, hgen⟩ := Module.Finite.exists_fin (R := Rᵐᵒᵖ) (M := V P)
  let ev : E →ₗ[S] (Fin n → V P) :=
    { toFun := fun f i => f (gen i)
      map_add' := fun _ _ => rfl
      map_smul' := fun s f => funext fun i => (hμ s (f (gen i))).symm }
  have hev : Function.Injective ev := fun f g hfg =>
    LinearMap.ext_on_range hgen fun i => congrFun hfg i
  have : IsArtinian S E := isArtinian_of_injective ev hev
  exact isArtinian_of_tower S this

omit [IsNoetherianRing Rᵐᵒᵖ] in
/-- Every element of `(Fin k → V)` is killed by `P`. -/
theorem smul_pi_V_eq_zero {k : Type*} {a : Rᵐᵒᵖ} (ha : a ∈ PO P) (w : k → V P) : a • w = 0 :=
  funext fun i => smul_V_eq_zero P ha (w i)

/-- The submodule of `V` swept out by a right ideal of `E`. -/
def img (J : Ideal (Module.End Rᵐᵒᵖ (V P))ᵐᵒᵖ) : Submodule Rᵐᵒᵖ (V P) :=
  ⨆ f : J, LinearMap.range (f : (Module.End Rᵐᵒᵖ (V P))ᵐᵒᵖ).unop

/-- Right ideals of `E` are recovered from the submodules of `V` they sweep out (`P` is
projective). -/
theorem le_of_img_le (hher : ∀ J : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ J)
    {J J' : Ideal (Module.End Rᵐᵒᵖ (V P))ᵐᵒᵖ} (h : img P J ≤ img P J') : J ≤ J' := by
  classical
  intro g hg
  have hgle : LinearMap.range g.unop ≤ img P J' :=
    (le_iSup (fun f : J => LinearMap.range (f : (Module.End Rᵐᵒᵖ (V P))ᵐᵒᵖ).unop) ⟨g, hg⟩).trans h
  have hfg : (LinearMap.range g.unop).FG := by
    rw [LinearMap.range_eq_map]; exact Submodule.FG.map _ Module.Finite.fg_top
  obtain ⟨t, ht⟩ := ((Submodule.fg_iff_compact _).mp hfg).exists_finset_of_le_iSup _ hgle
  let H : (t → V P) →ₗ[Rᵐᵒᵖ] V P := ∑ f : t, (f.val.val.unop) ∘ₗ LinearMap.proj f
  have hH (w : t → V P) : H w = ∑ f : t, f.val.val.unop (w f) := by
    simp [H]
  have hrange : LinearMap.range g.unop ≤ LinearMap.range H := by
    refine ht.trans (iSup₂_le fun f hf => ?_)
    rintro _ ⟨v, rfl⟩
    refine ⟨Pi.single ⟨f, hf⟩ v, ?_⟩
    rw [hH, Finset.sum_eq_single ⟨f, hf⟩]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  let gq : PO P →ₗ[Rᵐᵒᵖ] LinearMap.range H :=
    (g.unop ∘ₗ (Nsq P).mkQ).codRestrict _ fun y => hrange ⟨_, rfl⟩
  have := hher (PO P)
  obtain ⟨t₀, ht₀⟩ := Module.projective_lifting_property H.rangeRestrict gq H.surjective_rangeRestrict
  have hkill : Nsq P ≤ LinearMap.ker t₀ := by
    intro y hy
    refine Submodule.smul_induction_on (p := fun y => y ∈ LinearMap.ker t₀) hy ?_ ?_
    · intro a ha b _
      rw [LinearMap.mem_ker, map_smul, smul_pi_V_eq_zero P ha]
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  let tt := (Nsq P).liftQ t₀ hkill
  have hHt : H ∘ₗ tt = g.unop := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
    have := congrArg Subtype.val (LinearMap.congr_fun ht₀ y)
    simpa [tt, gq] using this
  have hg' : g = ∑ f : t, op (LinearMap.proj (R := Rᵐᵒᵖ) (φ := fun _ : t => V P) f ∘ₗ tt) * f.val.val := by
    apply unop_injective
    rw [← hHt]
    ext v
    simp [H, Finset.unop_sum]
  rw [hg']
  exact J'.sum_mem fun f _ => J'.mul_mem_left _ f.val.property

/-- `E` is right Noetherian. -/
theorem isNoetherianRing_end_op (hher : ∀ J : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ J) :
    IsNoetherianRing (Module.End Rᵐᵒᵖ (V P))ᵐᵒᵖ := by
  have hmono : Monotone (img P) := fun J J' hJ =>
    iSup_le fun f => le_iSup (fun f : J' => LinearMap.range (f : (Module.End Rᵐᵒᵖ (V P))ᵐᵒᵖ).unop)
      ⟨f.val, hJ f.property⟩
  have hsm : StrictMono (img P) := hmono.strictMono_of_injective fun J J' h =>
    le_antisymm (le_of_img_le P hher h.le) (le_of_img_le P hher h.ge)
  rw [IsNoetherianRing, isNoetherian_iff]
  exact hsm.wellFoundedGT

end EndRing

/-! ## `P` is a generator; `V` and `R / P` are right Artinian -/

section Generator

variable (P : Ideal R) [P.IsTwoSided]

omit [P.IsTwoSided] in
/-- `P` kills `R / P` on the right. -/
theorem smul_quot_eq_zero [P.IsTwoSided] {a : Rᵐᵒᵖ} (ha : a ∈ PO P) (q : Rᵐᵒᵖ ⧸ PO P) : a • q = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact (PO P).mul_mem_right b ha

/-- A nonzero ideal of a prime ring is a faithful right module. -/
theorem faithful_PO (hp : P_9 R) (hP0 : P ≠ ⊥) : FaithfulSMul Rᵐᵒᵖ (PO P) := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hd : ∀ y ∈ P, y * (a - b).unop = 0 := fun y hy => by
    have := congrArg (fun z : PO P => (z : Rᵐᵒᵖ).unop) (hab ⟨op y, hy⟩)
    simp only [Submodule.coe_smul, smul_eq_mul, unop_mul, unop_op] at this
    rw [unop_sub, mul_sub, this, sub_self]
  rcases hp x (a - b).unop (fun r => hd _ (P.mul_mem_right r hx)) with h | h
  · exact (hx0 h).elim
  · exact sub_eq_zero.mp (unop_injective (by simpa using h))

variable [IsNoetherianRing Rᵐᵒᵖ]

/-- Right FPF: `P` generates, `G : Pᵐ ↠ R`. -/
theorem exists_gen (hp : P_9 R) (hf : P_79.{u}.right R) (hP0 : P ≠ ⊥) :
    ∃ (m : ℕ) (G : (Fin m → PO P) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ), Function.Surjective G :=
  hf (PO P) inferInstance (faithful_PO P hp hP0)

/-- The endomorphism `[y] ↦ G(y) n` of `V`. -/
def genEnd (G : PO P →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (n : V P) : Module.End Rᵐᵒᵖ (V P) :=
  (Nsq P).liftQ (LinearMap.smulRight G n) fun y hy => by
    refine Submodule.smul_induction_on (p := fun y => y ∈ LinearMap.ker (LinearMap.smulRight G n))
      hy ?_ ?_
    · intro a ha b _
      rw [LinearMap.mem_ker, map_smul, smul_V_eq_zero P ha]
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy

omit [IsNoetherianRing Rᵐᵒᵖ] in
theorem genEnd_mk (G : PO P →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (n : V P) (y : PO P) :
    genEnd P G n (Submodule.Quotient.mk y) = G y • n := rfl

/-- **Morita, generator half**: submodules of `V` are recovered from the right ideals of maps
into them, so `V` is Artinian once `E` is right Artinian. -/
theorem isArtinian_V_of_end (hp : P_9 R) (hf : P_79.{u}.right R) (hP0 : P ≠ ⊥)
    [IsArtinianRing (Module.End Rᵐᵒᵖ (V P))ᵐᵒᵖ] : IsArtinian Rᵐᵒᵖ (V P) := by
  classical
  obtain ⟨m, G, hG⟩ := exists_gen P hp hf hP0
  obtain ⟨w, hw⟩ := hG 1
  let E := Module.End Rᵐᵒᵖ (V P)
  let ker' (N : Submodule Rᵐᵒᵖ (V P)) : Ideal Eᵐᵒᵖ :=
    { carrier := {x | LinearMap.range x.unop ≤ N}
      add_mem' := fun {x y} hx hy => by
        rintro _ ⟨v, rfl⟩
        exact N.add_mem (hx ⟨v, rfl⟩) (hy ⟨v, rfl⟩)
      zero_mem' := by rintro _ ⟨v, rfl⟩; exact N.zero_mem
      smul_mem' := fun a x hx => by
        rintro _ ⟨v, rfl⟩
        exact hx ⟨a.unop v, rfl⟩ }
  have hle (N N' : Submodule Rᵐᵒᵖ (V P)) (h : ker' N ≤ ker' N') : N ≤ N' := by
    intro n hn
    let h' (i : Fin m) := genEnd P (G ∘ₗ LinearMap.single Rᵐᵒᵖ (fun _ => PO P) i) n
    have hmem (i : Fin m) : op (h' i) ∈ ker' N := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact N.smul_mem _ hn
    have hn' : n = ∑ i, h' i (Submodule.Quotient.mk (w i)) := by
      simp only [h', genEnd_mk, LinearMap.comp_apply, ← Finset.sum_smul, ← map_sum,
        LinearMap.single_apply]
      rw [Finset.univ_sum_single, hw, one_smul]
    rw [hn']
    exact N'.sum_mem fun i _ => h (hmem i) ⟨_, rfl⟩
  have hsm : StrictMono ker' := by
    refine Monotone.strictMono_of_injective (fun N N' hN x hx => hx.trans hN) fun N N' he =>
      le_antisymm (hle N N' he.le) (hle N' N he.ge)
  exact hsm.wellFoundedLT

/-- `R / P` is right Artinian once `V` is (it is a quotient of `Vᵐ`). -/
theorem isArtinian_quotient_of_V (hp : P_9 R) (hf : P_79.{u}.right R) (hP0 : P ≠ ⊥)
    [IsArtinian Rᵐᵒᵖ (V P)] : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ PO P) := by
  classical
  obtain ⟨m, G, hG⟩ := exists_gen P hp hf hP0
  let Φ (i : Fin m) : V P →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ ⧸ PO P :=
    (Nsq P).liftQ ((PO P).mkQ ∘ₗ G ∘ₗ LinearMap.single Rᵐᵒᵖ (fun _ => PO P) i) fun y hy => by
      refine Submodule.smul_induction_on (p := fun y => y ∈ LinearMap.ker
        ((PO P).mkQ ∘ₗ G ∘ₗ LinearMap.single Rᵐᵒᵖ (fun _ => PO P) i)) hy ?_ ?_
      · intro a ha b _
        rw [LinearMap.mem_ker, map_smul]
        exact smul_quot_eq_zero P ha _
      · intro x y hx hy
        exact Submodule.add_mem _ hx hy
  let Ψ : (Fin m → V P) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ ⧸ PO P := ∑ i, Φ i ∘ₗ LinearMap.proj i
  have hΨ : Function.Surjective Ψ := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨w, rfl⟩ := hG x
    refine ⟨fun i => Submodule.Quotient.mk (w i), ?_⟩
    simp only [Ψ, Φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.liftQ_apply]
    rw [← map_sum, ← map_sum]
    simp only [LinearMap.single_apply]
    rw [Finset.univ_sum_single w]
    rfl
  exact isArtinian_of_surjective _ Ψ hΨ

end Generator

/-! ## Every nonzero prime factor ring is right Artinian -/

section PrimeFactor

variable [OreSet (nonZeroDivisors R)] [IsNoetherianRing Rᵐᵒᵖ]

local notation "Q" => OreLocalization (nonZeroDivisors R) R

/-- **Prime factor rings are right Artinian**: in a prime ring that is right hereditary and right FPF (with the left
classical quotient ring semisimple and f.g. left ideals projective, both consequences), `R / P`
is right Artinian for every nonzero prime ideal `P`. -/
theorem isArtinian_quotient_of_prime (hp : P_9 R)
    (hh : ∀ J : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ J) (hf : P_79.{u}.right R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L) [IsSemisimpleRing Q]
    (P : Ideal R) [P.IsTwoSided] (hPp : Lenagan.IsPrimeTS P) (hP0 : P ≠ ⊥) (hP1 : P ≠ ⊤) :
    IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ PO P) := by
  have hP1' : (1 : R) ∉ P := fun h => hP1 ((Ideal.eq_top_iff_one P).mpr h)
  let A := R ⧸ P
  let B := Aᵐᵒᵖ
  -- `B` is a prime left Noetherian ring.
  let σ : Rᵐᵒᵖ →+* B := (Ideal.Quotient.mk P).op
  have hσ : Function.Surjective σ := fun x => by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x.unop
    exact ⟨op y, unop_injective hy⟩
  have : RingHomSurjective σ := ⟨hσ⟩
  let σₗ : Rᵐᵒᵖ →ₛₗ[σ] B :=
    { toFun := σ
      map_add' := σ.map_add
      map_smul' := fun r x => σ.map_mul r x }
  have : IsNoetherianRing B := isNoetherian_of_surjective (M := Rᵐᵒᵖ) σₗ
    (LinearMap.range_eq_top.mpr hσ)
  have hBprime : ∀ a b : B, (∀ r : B, a * r * b = 0) → a = 0 ∨ b = 0 := by
    intro a b hab
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a.unop
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective b.unop
    have : ∀ r : R, y * r * x ∈ P := fun r => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, hx, hy]
      have h := congrArg unop (hab (op (Ideal.Quotient.mk P r)))
      simp only [unop_zero] at h
      rw [mul_assoc]
      exact h
    rcases hPp y x this with h | h
    · right
      apply unop_injective
      rw [← hy, unop_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact h
    · left
      apply unop_injective
      rw [← hx, unop_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact h
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hP1
  have hBsemi := Goldie.semiprime_of_prime hBprime
  let : OreSet (nonZeroDivisors B) := GoldieQuotient.oreSet hBsemi
  let S₀ := OreLocalization (nonZeroDivisors B) B
  have : IsSimpleRing S₀ := GoldieQuotient.isSimpleRing hBprime
  have : IsSemisimpleRing S₀ := GoldieQuotient.isSemisimpleRing hBsemi
  have : IsSemisimpleRing S₀ᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr inferInstance
  -- the left action of `S = S₀ᵐᵒᵖ` on `V`.
  let E := Module.End Rᵐᵒᵖ (V P)
  let f : B →+* Eᵐᵒᵖ := (lamBar P).op
  have hfu : ∀ s ∈ nonZeroDivisors B, IsUnit (f s) := fun s hs =>
    (isUnit_lamBar P hh (DartLean.unop_mem_nonZeroDivisors hs)).op
  let μ₀ : S₀ →+* Eᵐᵒᵖ := GoldieQuotient.lift f hfu
  let μ : S₀ᵐᵒᵖ →+* E := (RingEquiv.opOp E).symm.toRingHom.comp μ₀.op
  let α : R →+* S₀ᵐᵒᵖ :=
    (RingHom.op GoldieQuotient.ι).comp ((RingEquiv.opOp A).toRingHom.comp (Ideal.Quotient.mk P))
  have hμα (r : R) : μ (α r) = lam P r := by
    change (μ₀ (GoldieQuotient.ι (op (Ideal.Quotient.mk P r)))).unop = lam P r
    rw [GoldieQuotient.lift_ι]
    rfl
  have hα (r : R) (h0 : α r = 0) : r ∈ P := by
    have h1 : GoldieQuotient.ι (op (Ideal.Quotient.mk P r)) = (0 : S₀) := congrArg unop h0
    have h2 : op (Ideal.Quotient.mk P r) = (0 : B) :=
      GoldieQuotient.ι_injective (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg unop h2)
  let : Module S₀ᵐᵒᵖ (V P) := Module.compHom (V P) μ
  have : IsArtinian S₀ᵐᵒᵖ (V P) :=
    isArtinian_V hp hf hproj P hP1' α hα fun r v => by
      change μ (α r) v = lam P r v
      rw [hμα]
  have : IsArtinianRing E := isArtinianRing_end P μ fun _ _ => rfl
  have : IsNoetherianRing Eᵐᵒᵖ := isNoetherianRing_end_op P hh
  have : IsSemiprimaryRing Eᵐᵒᵖ := P_20.symmetric (inferInstance : IsSemiprimaryRing E)
  have : IsArtinianRing Eᵐᵒᵖ := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance
  have : IsArtinian Rᵐᵒᵖ (V P) := isArtinian_V_of_end P hp hf hP0
  exact isArtinian_quotient_of_V P hp hf hP0

end PrimeFactor

/-! ## All proper factor rings are right Artinian -/

/-- A two-sided ideal of `Rᵐᵒᵖ` viewed as an ideal of `R`. -/
def unopIdeal (B : Ideal Rᵐᵒᵖ) [B.IsTwoSided] : Ideal R where
  carrier := {x | op x ∈ B}
  add_mem' := fun ha hb => B.add_mem ha hb
  zero_mem' := B.zero_mem
  smul_mem' := fun r x (hx : op x ∈ B) => show op (r * x) ∈ B from B.mul_mem_right (op r) hx

instance (B : Ideal Rᵐᵒᵖ) [B.IsTwoSided] : (unopIdeal B).IsTwoSided :=
  ⟨fun {x} r (hx : op x ∈ B) => show op (x * r) ∈ B from B.mul_mem_left (op r) hx⟩

theorem PO_unopIdeal (B : Ideal Rᵐᵒᵖ) [B.IsTwoSided] : PO (unopIdeal B) = B := by
  ext z
  exact Iff.rfl

/-- The two-sided ideal generated by `B` and `a`. -/
def genWith (B : Ideal Rᵐᵒᵖ) (a : Rᵐᵒᵖ) : Ideal Rᵐᵒᵖ :=
  Ideal.span ((B : Set Rᵐᵒᵖ) ∪ {x | ∃ r, x = a * r})

theorem isTwoSided_genWith (B : Ideal Rᵐᵒᵖ) [B.IsTwoSided] (a : Rᵐᵒᵖ) :
    (genWith B a).IsTwoSided :=
  Lenagan.isTwoSided_span fun g hg s => by
    rcases hg with hg | ⟨r, rfl⟩
    · exact Or.inl (B.mul_mem_right s hg)
    · exact Or.inr ⟨r * s, by rw [mul_assoc]⟩

theorem le_genWith (B : Ideal Rᵐᵒᵖ) (a : Rᵐᵒᵖ) : B ≤ genWith B a :=
  fun _ hx => Ideal.subset_span (Or.inl hx)

theorem mem_genWith (B : Ideal Rᵐᵒᵖ) (a : Rᵐᵒᵖ) : a ∈ genWith B a :=
  Ideal.subset_span (Or.inr ⟨1, (mul_one a).symm⟩)

theorem mul_mem_of_mem_genWith {B : Ideal Rᵐᵒᵖ} [B.IsTwoSided] {a b : Rᵐᵒᵖ}
    (hab : ∀ r, a * r * b ∈ B) {x y : Rᵐᵒᵖ} (hx : x ∈ genWith B a) (hy : y ∈ genWith B b) :
    x * y ∈ B := by
  have hgen : ∀ g ∈ (B : Set Rᵐᵒᵖ) ∪ {x | ∃ r, x = a * r}, g * y ∈ B := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      intro g hg
      rcases hg with hg | ⟨r, rfl⟩
      · exact B.mul_mem_right z hg
      · rcases hz with hz | ⟨s, rfl⟩
        · exact B.mul_mem_left _ hz
        · rw [← mul_assoc]; exact B.mul_mem_right s (hab r)
    | zero => intro g _; rw [mul_zero]; exact B.zero_mem
    | add z w _ _ hz hw => intro g hg; rw [mul_add]; exact B.add_mem (hz g hg) (hw g hg)
    | smul t z _ hz =>
      intro g hg
      rw [smul_eq_mul, ← mul_assoc]
      refine hz _ ?_
      rcases hg with hg | ⟨r, rfl⟩
      · exact Or.inl (B.mul_mem_right t hg)
      · exact Or.inr ⟨r * t, by rw [mul_assoc]⟩
  induction hx using Submodule.span_induction with
  | mem z hz => exact hgen z hz
  | zero => rw [zero_mul]; exact B.zero_mem
  | add z w _ _ hz hw => rw [add_mul]; exact B.add_mem hz hw
  | smul t z _ hz => rw [smul_eq_mul, mul_assoc]; exact B.mul_mem_left t hz

section Factors

variable [OreSet (nonZeroDivisors R)] [IsNoetherianRing Rᵐᵒᵖ]

local notation "Q" => OreLocalization (nonZeroDivisors R) R

/-- Every nonzero proper factor ring is right Artinian (it is filtered by
modules over prime factor rings). -/
theorem isArtinian_quotient_of_ne_bot (hp : P_9 R)
    (hh : ∀ J : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ J) (hf : P_79.{u}.right R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L) [IsSemisimpleRing Q]
    (B : Ideal Rᵐᵒᵖ) [B.IsTwoSided] (hB0 : B ≠ ⊥) : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ B) := by
  have hwf : WellFoundedGT (Ideal Rᵐᵒᵖ) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  revert ‹B.IsTwoSided› hB0
  induction B using WellFoundedGT.induction with
  | _ B ih =>
  intro hB hB0
  by_cases hBt : B = ⊤
  · subst hBt
    infer_instance
  by_cases hprime : Lenagan.IsPrimeTS B
  · have hP : Lenagan.IsPrimeTS (unopIdeal B) := fun a b hab => by
      rcases hprime (op b) (op a) (fun r => by
          have := hab r.unop
          change op (a * r.unop * b) ∈ B at this
          simpa [mul_assoc] using this) with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hP0 : unopIdeal B ≠ ⊥ := by
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB0
      exact (Submodule.ne_bot_iff _).mpr ⟨z.unop, show op z.unop ∈ B from hz,
        fun h => hz0 (unop_injective h)⟩
    have hP1 : unopIdeal B ≠ ⊤ := fun h => hBt ((Ideal.eq_top_iff_one B).mpr
      (show op (1 : R) ∈ B from (Ideal.eq_top_iff_one (unopIdeal B)).mp h))
    have := isArtinian_quotient_of_prime hp hh hf hproj (unopIdeal B) hP hP0 hP1
    rwa [PO_unopIdeal] at this
  · unfold Lenagan.IsPrimeTS at hprime
    push Not at hprime
    obtain ⟨a, b, hab, ha, hb⟩ := hprime
    have h₁ := isTwoSided_genWith B a
    have h₂ := isTwoSided_genWith B b
    have hlt₁ : B < genWith B a := lt_of_le_of_ne (le_genWith B a) fun h =>
      ha (h ▸ mem_genWith B a)
    have hlt₂ : B < genWith B b := lt_of_le_of_ne (le_genWith B b) fun h =>
      hb (h ▸ mem_genWith B b)
    have hne (C : Ideal Rᵐᵒᵖ) (hC : B < C) : C ≠ ⊥ := fun h => hB0 (le_bot_iff.mp (h ▸ hC.le))
    have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ genWith B a) := ih _ hlt₁ (hne _ hlt₁)
    have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ genWith B b) := ih _ hlt₂ (hne _ hlt₂)
    let N : Submodule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ B) := Submodule.map B.mkQ (genWith B b)
    rw [isArtinian_iff_submodule_quotient N]
    refine ⟨?_, (Submodule.quotientQuotientEquivQuotient B (genWith B b) hlt₂.le).isArtinian_iff.mpr
      inferInstance⟩
    refine Lenagan.isArtinian_of_annihilated_of_isArtinian_quotient (genWith B a)
      fun m hm x => ?_
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp x.property
    apply Subtype.ext
    rw [Submodule.coe_smul, ← hzx, ← map_smul, Submodule.mkQ_apply, smul_eq_mul,
      Submodule.coe_zero, Submodule.Quotient.mk_eq_zero]
    exact mul_mem_of_mem_genWith hab hm hz

end Factors

/-! ## The prime case and the reduction to it -/

/-- **The prime case**: a prime, right hereditary, right FPF ring is left Noetherian.
The ring is right Noetherian, Goldie, left semihereditary and right bounded;
the missing step is that every proper factor ring is right Artinian
(`isArtinian_quotient_of_ne_bot`), after which finite generation transfers to the left by
fractional duality (`fg_of_isArtinian_rightQuotient`). -/
theorem P_64_left_of_prime (hp : P_9 R) (hh : P_70.right R) (hf : P_79.{u}.right R) :
    P_64.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact (inferInstance : IsNoetherianRing R)
  have hs := Goldie.semiprime_of_prime hp
  have hpo := P_9.symmetric hp
  have hNoOrth : FPFGoldie.NoInfCentralOrth Rᵐᵒᵖ := by
    rintro ⟨e, -, hc, h0, horth⟩
    rcases hpo (e 0) (e 1) (fun r => by rw [mul_assoc, ← hc 1 r, ← mul_assoc,
      horth 0 1 (by decide), zero_mul]) with h | h
    · exact h0 0 h
    · exact h0 1 h
  have hg := FPFGoldie.P_86_left_and_right_of_fpf (P_11.symmetric hs) hf hNoOrth
  have hNR : P_64.right R := T_274 ⟨hg.1.1, hh⟩
  have : IsNoetherianRing Rᵐᵒᵖ := hNR
  have hproj : P_71.left R := T_263 ⟨Or.inr hg.1.1, fun I _ => hh I⟩
  have hGL : P_86.left R := (RingProperty.left_iff_right_op R).mpr hg.2
  let : OreSet (nonZeroDivisors R) := T_254Aux.oreSetOfExists (Goldie.exists_ore hs hGL.2 hGL.1)
  have : IsSemisimpleRing (OreLocalization (nonZeroDivisors R) R) :=
    GoldieQuotient.isSemisimpleRing_of_goldie hs hGL.2 hGL.1
  have hbound := FPFNoetherianPrime.isLeftBounded_of_leftFPF hf hpo
  have hfg (L : Ideal R) (hL : IsEssential L) : L.FG := by
    obtain ⟨c, hcL, hc⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hs
      (Goldie.isLeftNonsingular_of_semiprime hs hGL.2) hGL.1 hL
    obtain ⟨B, hB, hB0, hBc⟩ := hbound (Ideal.span {op c})
      (by
        have hspan : (Ideal.span {op c} : Ideal Rᵐᵒᵖ) =
            LinearMap.range (LinearMap.mulRight Rᵐᵒᵖ (op c)) := by
          ext x
          rw [Ideal.mem_span_singleton', LinearMap.mem_range]
          rfl
        rw [hspan]
        exact Goldie.isEssential_range_mulRight hg.1.1
          (mem_nonZeroDivisors_iff.mp (DartLean.op_mem_nonZeroDivisors hc)).2)
    have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ B) := isArtinian_quotient_of_ne_bot hp hh hf hproj B hB0
    have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op c}) :=
      _root_.isArtinian_of_surjective _ (Submodule.factor hBc) (Submodule.factor_surjective hBc)
    exact fg_of_isArtinian_rightQuotient hc hproj L hcL
  refine ⟨fun L => ?_⟩
  obtain ⟨C, hLC, hess⟩ := exists_disjoint_sup_essential L
  let f : L × C →ₗ[R] R := L.subtype.coprod C.subtype
  have hf' : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨l, c⟩ he
    change (l : R) + c = 0 at he
    have hmem : (l : R) ∈ L ⊓ C := ⟨l.property, by
      rw [eq_neg_of_add_eq_zero_left he]
      exact C.neg_mem c.property⟩
    have h0 : (l : R) = 0 := by rwa [hLC.eq_bot, Submodule.mem_bot] at hmem
    exact Prod.ext (Subtype.ext h0) (Subtype.ext (by simpa [h0] using he))
  have hrange : LinearMap.range f = L ⊔ C := (Submodule.sup_eq_range L C).symm
  have : Module.Finite R (LinearMap.range f) := Module.Finite.of_fg (hrange.symm ▸ hfg _ hess)
  have : Module.Finite R (L × C) := Module.Finite.equiv (LinearEquiv.ofInjective f hf').symm
  exact Module.Finite.iff_fg.mp (Module.Finite.of_surjective (LinearMap.fst R L C)
    (fun l => ⟨(l, 0), rfl⟩))

open FPFNoetherianSemiprime in
/-- **A right hereditary, right FPF ring is left Noetherian**: a right hereditary, right FPF ring is left Noetherian.  It is
semiprime (`T_609`) and right Noetherian (`T_100522`, `T_100227`), hence a finite product of
directly irreducible, hence prime, factors (Faith–Page 3.4), each again right hereditary and right
FPF. -/
theorem P_64_left (hh : P_70.right R) (hf : P_79.{u}.right R) : P_64.left R := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact (inferInstance : IsNoetherianRing R)
  let S := Rᵐᵒᵖ
  have hS70 : P_70.left S := hh
  have hS79 : P_79.{u}.left S := hf
  have h73 : P_73.left S := T_61 (R := S) (T_59 (R := S) (T_58 (R := S) hS70))
  have hsp : P_11 R := (T_609.mp ⟨hf, h73⟩).2
  have hSsp : P_11 S := P_11.symmetric hsp
  have : IsNoetherianRing S :=
    T_100227_noetherian (R := S) ⟨hS70, T_100522 (R := S) ⟨T_58 (R := S) hS70, hS79⟩⟩
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_blocks_le (1 : S) IsIdempotentElem.one Set.one_mem_center
  have hco : CompleteOrthogonalIdempotents (fun i : s => (i : S)) :=
    { idem := fun i => (hs1 i i.property).1.1
      ortho := fun i j hij => hs2 i i.property j j.property (fun h => hij (Subtype.ext h))
      complete := by rw [Finset.sum_coe_sort s (fun x => x)]; exact hs3 }
  have hne : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩
    rw [hs, Finset.sum_empty] at hs3
    exact zero_ne_one hs3
  let Φ := hco.ringEquivOfIsMulCentral (fun i => (hs1 i i.property).1.2.1)
  have hcorner : ∀ i : s, P_64.left (hco.idem i).Cornerᵐᵒᵖ := fun i => by
    have hb := (hs1 i i.property).1
    have hic := hb.2.1
    let C := (hco.idem i).Corner
    have h38 := P_38_corner (hco.idem i) hic hb.2.2.2
    have h79 : P_79.{u}.left C := P_79_left_corner (hco.idem i) hic hS79
    have h70 : P_70.left C := MP_7_P_70 (hco.idem i) hS70
    have h11 : P_11 C := MP_7_P_11 (hco.idem i) hSsp
    have h9 : P_9 C := FPFGoldie.P_9_of_fpf_of_P_38 h11 h79 h38
    exact P_64_left_of_prime (R := Cᵐᵒᵖ) (P_9.symmetric h9)
      (P_70.well_defined (RingEquiv.opOp C) h70) (P_79.well_defined (RingEquiv.opOp C) h79)
  have hpi : P_64.left (∀ i : s, (hco.idem i).Corner)ᵐᵒᵖ :=
    P_64.well_defined (RingEquiv.piMulOpposite _).symm (MP_5_P_64 _ hcorner)
  have hSop : P_64.left Sᵐᵒᵖ := P_64.well_defined (RingEquiv.op Φ).symm hpi
  exact P_64.well_defined (RingEquiv.opOp R).symm hSop

end DartLean.RightHereditaryFPF
