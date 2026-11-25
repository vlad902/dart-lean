module

public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.ChainConditions.UniformDimension
public import DartLean.Slop.Divisibility.BezoutIdempotents
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

/-! # Layers of a representation in a semisimple ring, and the semiprime quotient

Let `ψ : R →+* Tᵐᵒᵖ` be a ring homomorphism into the opposite of a ring `T` whose left ideals have
ACC and DCC (e.g. `T` semisimple), with `ker ψ` inside the prime radical `P` of `R`.  `R` acts on
the left `T`-module `T` from the right, `r • m = m · ψ(r)`, commuting with the `T`-action.  Write
`A = R ⧸ P`.

* `SemisimpleRep.exists_layers`: there are finitely many pairs `N < N'` of `R`-stable left ideals
  of `T` (the factors of a `T`–`R` composition series of `T`) with
  `P = {r | N' ψ(r) ⊆ N for every pair}`.  The ideal `{r | N' ψ(r) ⊆ N}` of a covering pair is
  prime, the ordered product of these ideals kills `T`, and `ker ψ ⊆ P`.
* `SemisimpleRep.wellFoundedGT_rightAnnihilator`: **`A` has ACC on right annihilators.**  For
  `X ⊆ A`, `y ∈ r_A(X)` iff `N' ψ(y)` lies in the left ideal `{k ∈ N' | k ψ(X) ⊆ N}` for every pair;
  these left ideals grow as `X` shrinks, and `T` is left Noetherian.
* `SemisimpleRep.P_85_right_quotient`: if `T` is semisimple and `R` is **right Bézout**, then **`A`
  has finite right uniform dimension**.  Independent nonzero right ideals `x̄ᵢ A` (`i < m`) give, by
  Bézout, elements with `v̄ᵢ t̄ⱼ = δᵢⱼ v̄ᵢ`, `v̄ᵢ ≠ 0`; on a pair `(N, N')` where `ψ(v_j)` acts
  nontrivially for `j ∈ J`, a complement of `{k ∈ N' | k ψ(vᵢ) ∈ N ∀ i ∈ J}` contains `|J|`
  independent left ideals, so `|J| ≤ udim T` and `m ≤ (number of pairs) · udim T`.

The argument is a faithful representation from the injective hull, then the rank estimate,
with the matrix representation `A ↪ ∏ End_T(N'/N)ᵒᵖ` replaced by the pairs themselves.  The
representation is supplied by `HullSemisimpleRep.exists_rep` for any ring with finite left uniform
dimension (kernel the left singular ideal).
-/

universe u v

open MulOpposite

namespace DartLean

namespace SemisimpleRep

variable {R : Type u} [Ring R] {T : Type v} [Ring T] (ψ : R →+* Tᵐᵒᵖ)

/-- `N` is stable under the right action `m ↦ m · ψ(r)` of `R`. -/
def Stable (N : Submodule T T) : Prop := ∀ r : R, ∀ m ∈ N, m * unop (ψ r) ∈ N

/-- `r` carries `N'` into `N`: `N' · ψ(r) ⊆ N`. -/
def Carries (N N' : Submodule T T) (r : R) : Prop := ∀ m ∈ N', m * unop (ψ r) ∈ N

theorem unop_map_mul (r s : R) : unop (ψ (r * s)) = unop (ψ s) * unop (ψ r) := by
  rw [map_mul, unop_mul]

theorem stable_bot : Stable ψ (⊥ : Submodule T T) := fun r m hm => by
  rw [Submodule.mem_bot] at hm ⊢; rw [hm, zero_mul]

theorem stable_top : Stable ψ (⊤ : Submodule T T) := fun _ _ _ => Submodule.mem_top

variable {ψ}

/-- The two-sided ideal `{r | N' ψ(r) ⊆ N}` of a pair of stable left ideals. -/
def carriesIdeal {N N' : Submodule T T} (hN : Stable ψ N) (hN' : Stable ψ N') : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r | Carries ψ N N' r}
    (show Carries ψ N N' 0 from fun m _ => by simp)
    (fun {a b} (ha : Carries ψ N N' a) (hb : Carries ψ N N' b) =>
      show Carries ψ N N' (a + b) from fun m hm => by
        rw [map_add, unop_add, mul_add]; exact N.add_mem (ha m hm) (hb m hm))
    (fun {a} (ha : Carries ψ N N' a) => show Carries ψ N N' (-a) from fun m hm => by
      rw [map_neg, unop_neg, mul_neg]; exact N.neg_mem (ha m hm))
    (fun {x y} (hy : Carries ψ N N' y) => show Carries ψ N N' (x * y) from fun m hm => by
      rw [unop_map_mul, ← mul_assoc]; exact hN x _ (hy m hm))
    (fun {x y} (hx : Carries ψ N N' x) => show Carries ψ N N' (x * y) from fun m hm => by
      rw [unop_map_mul, ← mul_assoc]; exact hx _ (hN' y m hm))

theorem mem_carriesIdeal {N N' : Submodule T T} {hN : Stable ψ N} {hN' : Stable ψ N'} {r : R} :
    r ∈ carriesIdeal hN hN' ↔ Carries ψ N N' r := by
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- **A covering pair gives a prime ideal.**  If `N < N'` are stable with no stable left ideal
strictly between, `{r | N' ψ(r) ⊆ N}` is prime: if `b` does not carry `N'` into `N`, the stable
left ideal `N + Σᵣ N' ψ(r b)` is `N'`, and `a R b ⊆ H` then makes `a` carry it into `N`. -/
theorem isPrimeIdeal_carriesIdeal {N N' : Submodule T T} (hN : Stable ψ N) (hN' : Stable ψ N')
    (hlt : N < N') (hcov : ∀ K, Stable ψ K → N < K → K ≤ N' → K = N') :
    IsPrimeIdeal (carriesIdeal hN hN') := by
  refine ⟨fun htop => ?_, fun a b hab => ?_⟩
  · have h1 : (1 : R) ∈ carriesIdeal hN hN' := htop ▸ (by simp : (1 : R) ∈ (⊤ : TwoSidedIdeal R))
    rw [mem_carriesIdeal] at h1
    exact hlt.not_ge fun m hm => by simpa using h1 m hm
  · by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    rw [mem_carriesIdeal] at ha hb
    let K : Submodule T T :=
      N ⊔ ⨆ r : R, N'.map (LinearMap.mulRight T (unop (ψ (r * b))))
    have hmap : ∀ (r : R) (c : T) (L : Submodule T T),
        (N'.map (LinearMap.mulRight T (unop (ψ (r * b))))) ≤ L.comap (LinearMap.mulRight T c) ↔
          ∀ m ∈ N', m * unop (ψ (r * b)) * c ∈ L := by
      intro r c L
      rw [Submodule.map_le_iff_le_comap]
      exact ⟨fun h m hm => h hm, fun h m hm => h m hm⟩
    have hKs : Stable ψ K := by
      intro s m hm
      have hle : K ≤ K.comap (LinearMap.mulRight T (unop (ψ s))) := by
        refine sup_le (fun n hn => le_sup_left (a := N) (hN s n hn)) (iSup_le fun r => ?_)
        rw [hmap]
        intro m hm
        have : m * unop (ψ (r * b)) * unop (ψ s) = m * unop (ψ (s * r * b)) := by
          simp only [unop_map_mul, mul_assoc]
        rw [this]
        exact le_sup_right (a := N) (le_iSup (fun r : R =>
          N'.map (LinearMap.mulRight T (unop (ψ (r * b))))) (s * r) ⟨m, hm, rfl⟩)
      exact hle hm
    have hKN' : K ≤ N' := sup_le hlt.le (iSup_le fun r => by
      rw [Submodule.map_le_iff_le_comap]
      exact fun m hm => hN' (r * b) m hm)
    have hNK : N < K := by
      refine lt_of_le_of_ne le_sup_left fun he => hb ?_
      intro m hm
      have : m * unop (ψ b) ∈ K := le_sup_right (a := N) (le_iSup (fun r : R =>
          N'.map (LinearMap.mulRight T (unop (ψ (r * b))))) 1 ⟨m, hm, by simp⟩)
      rwa [← he] at this
    have hKeq := hcov K hKs hNK hKN'
    refine ha fun m hm => ?_
    have hle : K ≤ N.comap (LinearMap.mulRight T (unop (ψ a))) := by
      refine sup_le (fun n hn => hN a n hn) (iSup_le fun r => ?_)
      rw [hmap]
      intro m hm
      have : m * unop (ψ (r * b)) * unop (ψ a) = m * unop (ψ (a * r * b)) := by
        simp only [unop_map_mul, mul_assoc]
      rw [this]
      exact (mem_carriesIdeal.mp (hab r)) m hm
    exact hle (hKeq ▸ hm)

/-- A nonzero stable left ideal has a maximal stable left ideal strictly below it. -/
theorem exists_cover [IsNoetherianRing T] {N' : Submodule T T} (hne : N' ≠ ⊥) :
    ∃ N, Stable ψ N ∧ N < N' ∧ ∀ K, Stable ψ K → N < K → K ≤ N' → K = N' := by
  obtain ⟨N, ⟨hNs, hNlt⟩, hmax⟩ := (wellFounded_gt (α := Submodule T T)).has_min
    {N | Stable ψ N ∧ N < N'} ⟨⊥, stable_bot ψ, bot_lt_iff_ne_bot.mpr hne⟩
  refine ⟨N, hNs, hNlt, fun K hK hNK hKN' => ?_⟩
  by_contra hne'
  exact hmax K ⟨hK, lt_of_le_of_ne hKN' hne'⟩ hNK

/-- The layer data below a stable left ideal `N'`: finitely many pairs whose carrying ideals
contain the prime radical, such that every prime containing `ann(N')` contains one of them. -/
theorem exists_layers_aux [IsNoetherianRing T] [IsArtinianRing T] (N' : Submodule T T) :
    Stable ψ N' → ∃ l : List (Submodule T T × Submodule T T),
      (∀ p ∈ l, Stable ψ p.1 ∧ Stable ψ p.2 ∧ ∀ r ∈ primeRadical R, Carries ψ p.1 p.2 r) ∧
      ∀ Q : TwoSidedIdeal R, IsPrimeIdeal Q → (∀ r, Carries ψ ⊥ N' r → r ∈ Q) →
        ∃ p ∈ l, ∀ r, Carries ψ p.1 p.2 r → r ∈ Q := by
  induction N' using WellFoundedLT.induction with
  | _ N' ih =>
  intro hN'
  by_cases hbot : N' = ⊥
  · subst hbot
    refine ⟨[], by simp, fun Q hQ hann => ?_⟩
    exfalso
    have h1 : (1 : R) ∈ Q := hann 1 fun m hm => by
      rw [Submodule.mem_bot] at hm ⊢; rw [hm, zero_mul]
    exact hQ.1 ((TwoSidedIdeal.one_mem_iff Q).mp h1)
  obtain ⟨N, hNs, hlt, hcov⟩ := exists_cover (ψ := ψ) hbot
  obtain ⟨l, hl, hlQ⟩ := ih N hlt hNs
  have hprime := isPrimeIdeal_carriesIdeal hNs hN' hlt hcov
  refine ⟨(N, N') :: l, ?_, fun Q hQ hann => ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hNs, hN', fun r hr => mem_carriesIdeal.mp (primeRadical_le hprime hr)⟩
    · exact hl p hp
  · by_cases hH : ∀ r, Carries ψ N N' r → r ∈ Q
    · exact ⟨(N, N'), List.mem_cons_self, hH⟩
    push Not at hH
    obtain ⟨h, hh, hhQ⟩ := hH
    obtain ⟨p, hp, hpQ⟩ := hlQ Q hQ fun t ht => by
      have : ∀ r, t * r * h ∈ Q := fun r => hann _ fun m hm => by
        have e : m * unop (ψ (t * r * h)) = m * unop (ψ h) * unop (ψ r) * unop (ψ t) := by
          simp only [unop_map_mul, mul_assoc]
        rw [e]
        exact ht _ (hNs r _ (hh m hm))
      rcases hQ.2 t h this with h1 | h1
      · exact h1
      · exact absurd h1 hhQ
    exact ⟨p, List.mem_cons_of_mem _ hp, hpQ⟩

/-- **The layers of the representation.**  If `ker ψ ⊆ P`, there are finitely many pairs of
stable left ideals of `T` whose carrying ideals all contain `P` and intersect to `P`. -/
theorem exists_layers [IsNoetherianRing T] [IsArtinianRing T]
    (hker : ∀ r, ψ r = 0 → r ∈ primeRadical R) :
    ∃ l : List (Submodule T T × Submodule T T),
      (∀ p ∈ l, Stable ψ p.1 ∧ Stable ψ p.2 ∧ ∀ r ∈ primeRadical R, Carries ψ p.1 p.2 r) ∧
      ∀ r, (∀ p ∈ l, Carries ψ p.1 p.2 r) → r ∈ primeRadical R := by
  obtain ⟨l, hl, hlQ⟩ := exists_layers_aux (ψ := ψ) ⊤ (stable_top ψ)
  refine ⟨l, hl, fun r hr => mem_primeRadical.mpr fun Q hQ => ?_⟩
  obtain ⟨p, hp, hpQ⟩ := hlQ Q hQ fun s hs => by
    have h1 := hs 1 Submodule.mem_top
    rw [Submodule.mem_bot, one_mul] at h1
    exact primeRadical_le hQ (hker s (by rw [← op_unop (ψ s), h1, op_zero]))
  exact hpQ r (hr p hp)

/-! ### ACC on right annihilators of `R ⧸ P` -/

section Quotient

variable (R) in
/-- A chosen lift `R ⧸ P → R`. -/
noncomputable def lift : R ⧸ (primeRadical R).asIdeal → R :=
  Function.surjInv Ideal.Quotient.mk_surjective

theorem mk_lift (a : R ⧸ (primeRadical R).asIdeal) : Ideal.Quotient.mk _ (lift R a) = a :=
  Function.surjInv_eq _ a

theorem mul_eq_zero_iff (a b : R ⧸ (primeRadical R).asIdeal) :
    a * b = 0 ↔ lift R a * lift R b ∈ primeRadical R := by
  conv_lhs => rw [← mk_lift a, ← mk_lift b, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    TwoSidedIdeal.mem_asIdeal]

variable (ψ) in
/-- `{k ∈ N' | k ψ(x) ∈ N for all x ∈ X}` (`x` through the chosen lift). -/
noncomputable def annIn (N N' : Submodule T T) (X : Set (R ⧸ (primeRadical R).asIdeal)) : Submodule T T :=
  N' ⊓ ⨅ x ∈ X, N.comap (LinearMap.mulRight T (unop (ψ (lift R x))))

theorem mem_annIn {N N' : Submodule T T} {X : Set (R ⧸ (primeRadical R).asIdeal)} {k : T} :
    k ∈ annIn ψ N N' X ↔ k ∈ N' ∧ ∀ x ∈ X, k * unop (ψ (lift R x)) ∈ N := by
  simp [annIn, Submodule.mem_iInf, LinearMap.mulRight_apply]

theorem annIn_anti {N N' : Submodule T T} {X Y : Set (R ⧸ (primeRadical R).asIdeal)}
    (hXY : X ⊆ Y) : annIn ψ N N' Y ≤ annIn ψ N N' X := fun _ hk =>
  mem_annIn.mpr ⟨(mem_annIn.mp hk).1, fun x hx => (mem_annIn.mp hk).2 x (hXY hx)⟩

/-- **Right annihilators of `R ⧸ P` through the layers**: `X y = 0` iff `N' ψ(y)` lies in
`annIn N N' X` for every pair. -/
theorem forall_mul_eq_zero_iff {l : List (Submodule T T × Submodule T T)}
    (hl : ∀ p ∈ l, Stable ψ p.1 ∧ Stable ψ p.2 ∧ ∀ r ∈ primeRadical R, Carries ψ p.1 p.2 r)
    (hP : ∀ r, (∀ p ∈ l, Carries ψ p.1 p.2 r) → r ∈ primeRadical R)
    (X : Set (R ⧸ (primeRadical R).asIdeal)) (y : R ⧸ (primeRadical R).asIdeal) :
    (∀ x ∈ X, x * y = 0) ↔
      ∀ p ∈ l, ∀ m ∈ p.2, m * unop (ψ (lift R y)) ∈ annIn ψ p.1 p.2 X := by
  simp_rw [mul_eq_zero_iff, mem_annIn]
  constructor
  · intro h p hp m hm
    refine ⟨(hl p hp).2.1 _ m hm, fun x hx => ?_⟩
    have := (hl p hp).2.2 _ (h x hx) m hm
    rwa [unop_map_mul, ← mul_assoc] at this
  · intro h x hx
    refine hP _ fun p hp m hm => ?_
    rw [unop_map_mul, ← mul_assoc]
    exact (h p hp m hm).2 x hx

/-- **`R ⧸ P` has ACC on right annihilators** (left annihilators of the opposite ring) whenever
`R` has a representation `ψ : R →+* Tᵐᵒᵖ`, `T` left Artinian and left Noetherian, with
`ker ψ ⊆ P`. -/
theorem wellFoundedGT_rightAnnihilator [IsNoetherianRing T] [IsArtinianRing T]
    (hker : ∀ r, ψ r = 0 → r ∈ primeRadical R) :
    WellFoundedGT {I : Ideal (R ⧸ (primeRadical R).asIdeal)ᵐᵒᵖ //
      ∃ X : Set (R ⧸ (primeRadical R).asIdeal)ᵐᵒᵖ, I = leftAnnihilator X} := by
  obtain ⟨l, hl, hP⟩ := exists_layers hker
  refine wellFoundedGT_of_forall_not_strictMono fun f hf => ?_
  let Y : ℕ → Set (R ⧸ (primeRadical R).asIdeal) := fun n => {x | ∀ y ∈ (f n).val, x * unop y = 0}
  have hfY : ∀ n y, y ∈ (f n).val ↔ ∀ x ∈ Y n, x * unop y = 0 := by
    intro n y
    obtain ⟨X, hX⟩ := (f n).property
    refine ⟨fun hy x hx => hx y hy, fun h => ?_⟩
    rw [hX, mem_leftAnnihilator]
    intro x hx
    have hxY : unop x ∈ Y n := fun y' hy' => by
      rw [hX, mem_leftAnnihilator] at hy'
      rw [← unop_mul, hy' x hx, unop_zero]
    rw [← op_unop (y * x), unop_mul, h _ hxY, op_zero]
  have hYanti : ∀ n n', n ≤ n' → Y n' ⊆ Y n := fun n n' hnn' x hx y hy =>
    hx y (hf.monotone hnn' hy)
  have hstab : ∀ i : Fin l.length, ∃ N, ∀ n, N ≤ n →
      annIn ψ (l.get i).1 (l.get i).2 (Y N) = annIn ψ (l.get i).1 (l.get i).2 (Y n) := by
    intro i
    let g : ℕ →o Submodule T T :=
      ⟨fun n => annIn ψ (l.get i).1 (l.get i).2 (Y n), fun n n' h => annIn_anti (hYanti n n' h)⟩
    exact WellFoundedGT.monotone_chain_condition g
  choose Ns hNs using hstab
  set N := Finset.univ.sup Ns
  have hNi : ∀ i, Ns i ≤ N := fun i => Finset.le_sup (Finset.mem_univ i)
  have heq : f N = f (N + 1) := by
    refine Subtype.ext (Submodule.ext fun y => ?_)
    rw [hfY, hfY, forall_mul_eq_zero_iff hl hP, forall_mul_eq_zero_iff hl hP]
    have hY : ∀ p ∈ l, annIn ψ p.1 p.2 (Y N) = annIn ψ p.1 p.2 (Y (N + 1)) := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      rw [← hNs i N (hNi i), ← hNs i (N + 1) ((hNi i).trans (Nat.le_succ N))]
    exact forall₂_congr fun p hp => by rw [hY p hp]
  exact (hf (Nat.lt_succ_self N)).ne heq

end Quotient

/-! ### Finite right uniform dimension of `R ⧸ P` for right Bézout `R` -/

section Rank

/-- **The rank estimate on one pair.**  Let `T` be semisimple, `N, N'` left ideals and
`Vᵢ, τᵢ ∈ T` (`i ∈ J`) with `N' τⱼ ⊆ N'`, `m τⱼ Vᵢ ≡ δᵢⱼ m Vᵢ (mod N)` on `N'` and `N' Vⱼ ⊄ N`.
Then `T` contains `|J|` independent nonzero left ideals: with `K = {k ∈ N' | k Vᵢ ∈ N ∀ i}` and
`K'` a complement of `K` inside `N'`, the left ideals `K' ∩ (N' τⱼ + K)` are independent. -/
theorem hasIndepChain_card [IsSemisimpleRing T] {ι : Type*} [DecidableEq ι]
    {N N' : Submodule T T} (J : Finset ι) (V τ : ι → T)
    (hτ : ∀ j ∈ J, ∀ m ∈ N', m * τ j ∈ N')
    (hrel : ∀ i ∈ J, ∀ j ∈ J, ∀ m ∈ N', m * τ j * V i - (if i = j then m * V i else 0) ∈ N)
    (hne : ∀ j ∈ J, ∃ m ∈ N', m * V j ∉ N) :
    HasIndepChain J.card (⊤ : Submodule T T) := by
  set K : Submodule T T := N' ⊓ ⨅ i ∈ J, N.comap (LinearMap.mulRight T (V i)) with hK
  have hmemK : ∀ k, k ∈ K ↔ k ∈ N' ∧ ∀ i ∈ J, k * V i ∈ N := fun k => by
    simp [hK, Submodule.mem_iInf, LinearMap.mulRight_apply]
  obtain ⟨C, hC⟩ := exists_isCompl K
  set K' := C ⊓ N' with hK'
  let D : Finset ι → Submodule T T := fun S => K' ⊓ ⨅ i ∈ J \ S, N.comap (LinearMap.mulRight T (V i))
  have hmemD : ∀ S k, k ∈ D S ↔ k ∈ K' ∧ ∀ i ∈ J \ S, k * V i ∈ N := fun S k => by
    simp [D, Submodule.mem_iInf, LinearMap.mulRight_apply]
  let B : ι → Submodule T T := fun j => K' ⊓ (N'.map (LinearMap.mulRight T (τ j)) ⊔ K)
  -- elements of `B j` are moved into `N` by every `Vᵢ`, `i ≠ j`
  have hB : ∀ j ∈ J, ∀ b ∈ B j, ∀ i ∈ J, i ≠ j → b * V i ∈ N := by
    intro j hj b hb i hi hij
    obtain ⟨x, hx, k, hk, rfl⟩ := Submodule.mem_sup.mp hb.2
    obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.mp hx
    rw [LinearMap.mulRight_apply, add_mul]
    refine N.add_mem ?_ (((hmemK k).mp hk).2 i hi)
    simpa [hij] using hrel i hi j hj n hn
  have hBne : ∀ j ∈ J, B j ≠ ⊥ := by
    intro j hj
    obtain ⟨m, hm, hmV⟩ := hne j hj
    have hxK : m * τ j ∉ K := fun hxK => hmV <| by
      have h1 := ((hmemK _).mp hxK).2 j hj
      have h2 := hrel j hj j hj m hm
      simp only [ite_true] at h2
      have := N.sub_mem h1 h2
      rwa [sub_sub_cancel] at this
    obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.mp
      (hC.sup_eq_top ▸ Submodule.mem_top (x := m * τ j))
    have hcN' : c ∈ N' := by
      rw [← sub_eq_of_eq_add' hkc.symm]
      exact N'.sub_mem (hτ j hj m hm) ((hmemK k).mp hk).1
    refine (Submodule.ne_bot_iff _).mpr ⟨c, ⟨⟨hc, hcN'⟩, Submodule.mem_sup.mpr
      ⟨m * τ j, ⟨m, hm, rfl⟩, -k, K.neg_mem hk, ?_⟩⟩, fun hc0 => hxK ?_⟩
    · rw [← hkc]; abel
    · rw [← hkc, hc0, add_zero]; exact hk
  have key : ∀ S ⊆ J, HasIndepChain S.card (D S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; trivial
    | insert j S hjS ih =>
      intro hSJ
      have hj : j ∈ J := hSJ (Finset.mem_insert_self j S)
      rw [Finset.card_insert_of_notMem hjS]
      refine ⟨B j, D S, hBne j hj, fun b hb => (hmemD _ b).mpr ⟨hb.1, fun i hi => ?_⟩,
        fun k hk => (hmemD _ k).mpr ⟨((hmemD S k).mp hk).1, fun i hi => ?_⟩, ?_,
        ih (fun i hi => hSJ (Finset.mem_insert_of_mem hi))⟩
      · rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hi
        exact hB j hj b hb i hi.1 hi.2.1
      · rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hi
        exact ((hmemD S k).mp hk).2 i (Finset.mem_sdiff.mpr ⟨hi.1, hi.2.2⟩)
      · refine Submodule.disjoint_def.mpr fun b hbB hbD => ?_
        have hbK : b ∈ K := (hmemK b).mpr ⟨hbB.1.2, fun i hi => by
          by_cases hij : i = j
          · subst hij
            exact ((hmemD S b).mp hbD).2 i (Finset.mem_sdiff.mpr ⟨hi, hjS⟩)
          · exact hB j hj b hbB i hi hij⟩
        exact Submodule.disjoint_def.mp hC.disjoint b hbK hbB.1.1
  exact (key J subset_rfl).mono le_top

/-- An independent family vanishes termwise on a vanishing finite sum. -/
theorem eq_zero_of_sum_eq_zero {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
    {f : ℕ → Submodule S M} (hind : iSupIndep f) {m : ℕ} (z : Fin m → M)
    (hz : ∀ i : Fin m, z i ∈ f i) (hsum : ∑ i, z i = 0) (j : Fin m) : z j = 0 := by
  classical
  have hj : z j = -∑ i ∈ Finset.univ.erase j, z i := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ j), hsum]
  refine Submodule.disjoint_def.mp (hind (j : ℕ)) (z j) (hz j) ?_
  rw [hj]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
  have hij : (i : ℕ) ≠ j := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
  exact le_iSup₂ (f := fun k (_ : k ≠ (j : ℕ)) => f k) (i : ℕ) hij (hz i)

/-- **`R ⧸ P` has finite right uniform dimension** when `R` is right Bézout and has a
representation `ψ : R →+* Tᵐᵒᵖ` in a semisimple ring with `ker ψ ⊆ P`: `m` independent nonzero
right ideals give, by Bézout, `v̄ᵢ ≠ 0`, `t̄ⱼ` with `v̄ᵢ t̄ⱼ = δᵢⱼ v̄ᵢ`, and each `vⱼ` acts
nontrivially on some pair, so `m ≤ (number of pairs) · udim T` (`hasIndepChain_card`). -/
theorem P_85_right_quotient [IsSemisimpleRing T] (hker : ∀ r, ψ r = 0 → r ∈ primeRadical R)
    (hb : IsBezout Rᵐᵒᵖ) : P_85.right (R ⧸ (primeRadical R).asIdeal) := by
  classical
  obtain ⟨l, hl, hP⟩ := exists_layers hker
  have hTfin : HasFiniteUniformDimension T T := hasFiniteUniformDimension_of_isNoetherian
  set c := (udim T T).toNat
  rintro ⟨f, hne, hind⟩
  set m := l.length * c + 1 with hm
  have hex : ∀ n, ∃ y ∈ f n, y ≠ 0 := fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  choose y hyf hy0 using hex
  let π := Ideal.Quotient.mk (primeRadical R).asIdeal
  have hπ : ∀ r, π r = 0 ↔ r ∈ primeRadical R := fun r => by
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  let x : Fin m → R := fun i => lift R (unop (y i))
  have hπx : ∀ i, π (x i) = unop (y i) := fun i => mk_lift _
  obtain ⟨g, hgx, a, hga⟩ := BezoutIdempotents.exists_right_gcd_fintype hb x
  choose b hb' using hgx
  -- independence in `R ⧸ P`
  have hind' : ∀ cc : Fin m → R ⧸ (primeRadical R).asIdeal,
      ∑ i : Fin m, unop (y i) * cc i = 0 → ∀ i : Fin m, unop (y i) * cc i = 0 := by
    intro cc hcc i
    have := eq_zero_of_sum_eq_zero hind (fun i : Fin m => op (cc i) * y i)
      (fun i => Submodule.smul_mem _ (op (cc i)) (hyf i))
      (by rw [← op_unop (∑ i : Fin m, op (cc i) * y i), Finset.unop_sum]; simp [hcc]) i
    rw [← op_unop (op (cc i) * y i), unop_mul, unop_op] at this
    exact op_injective (by rw [this, op_zero])
  have hπg : π g = ∑ i : Fin m, unop (y i) * π (a i) := by
    rw [hga, map_sum]; simp only [map_mul, hπx]
  let v : Fin m → R := fun i => x i * a i
  let t : Fin m → R := fun j => b j * a j
  have hb'' : ∀ j, π g * π (b j) = unop (y j) := fun j => by rw [← map_mul, ← hb' j, hπx]
  have hrel : ∀ i j, v i * t j - (if i = j then v i else 0) ∈ primeRadical R := by
    intro i j
    have h := hind' (fun k => π (a k) * (π (b j) * π (a j)) - if k = j then π (a j) else 0) (by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [sub_eq_zero]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← hπg, hb'']) i
    rw [← hπ]
    have e : π (v i * t j - (if i = j then v i else 0)) =
        unop (y i) * (π (a i) * (π (b j) * π (a j)) - if i = j then π (a j) else 0) := by
      split_ifs with hij
      · subst hij; simp only [v, t, map_sub, map_mul, hπx, mul_sub, mul_assoc]
      · simp only [v, t, map_mul, hπx, sub_zero, mul_assoc]
    rw [e, h]
  have hv : ∀ j, v j ∉ primeRadical R := by
    intro j hvj
    have h := hind' (fun k => π (a k) * π (b j) - if k = j then 1 else 0) (by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [sub_eq_zero]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, ← hπg, hb'']) j
    simp only [ite_true, mul_sub, mul_one, sub_eq_zero] at h
    apply hy0 j
    have h0 : unop (y j) * π (a j) = 0 := by
      rw [← hπx, ← map_mul]; exact (hπ _).mpr hvj
    have : unop (y j) = 0 := by rw [← h, ← mul_assoc, h0, zero_mul]
    rw [← op_unop (y j), this, op_zero]
  -- the layers
  let Jp : Fin l.length → Finset (Fin m) := fun k =>
    Finset.univ.filter fun j => ¬ Carries ψ (l.get k).1 (l.get k).2 (v j)
  have hcard : ∀ k, (Jp k).card ≤ c := by
    intro k
    have hk := hl (l.get k) (List.get_mem l k)
    have hch := hasIndepChain_card (N := (l.get k).1) (N' := (l.get k).2) (Jp k)
      (fun i => unop (ψ (v i))) (fun j => unop (ψ (t j)))
      (fun j _ m hm => hk.2.1 _ m hm)
      (fun i _ j _ mm hmm => by
        have := hk.2.2 _ (hrel i j) mm hmm
        rw [map_sub, unop_sub, mul_sub, unop_map_mul, ← mul_assoc] at this
        by_cases hij : i = j
        · simpa [hij] using this
        · simpa [hij] using this)
      (fun j hj => by
        have := (Finset.mem_filter.mp hj).2
        simp only [Carries, not_forall] at this
        obtain ⟨mm, hmm, h⟩ := this
        exact ⟨mm, hmm, h⟩)
    have := (hasIndepChain_le_udim hch).trans (udim_eq_toNat hTfin).le
    exact_mod_cast this
  have hcover : (Finset.univ : Finset (Fin m)) ⊆ Finset.univ.biUnion Jp := by
    intro j _
    by_contra hj
    refine hv j (hP _ fun p hp => ?_)
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
    by_contra hc
    exact hj (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hc⟩⟩)
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : ∑ k, (Jp k).card ≤ ∑ _k : Fin l.length, c := Finset.sum_le_sum fun k _ => hcard k
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at h1 h2
  omega

end Rank

end SemisimpleRep

end DartLean
