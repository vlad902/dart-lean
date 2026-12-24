module

public import DartLean.Slop.Socle.SemiprimeMaxNonsingular
public import DartLean.Slop.Socle.VRingCountableNonsingular
public import DartLean.Slop.RingTheorems.T_387
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_47.Meta
public import DartLean.Slop.RingProperties.P_75.Meta

@[expose] public section

universe u

namespace DartLean

/-! # A countable exchange left V ring is von Neumann regular

Left-handed (`P_75.left`).  This is the countable case of Davvaz–Nazemian–Srivastava's Question 2
("is an exchange V ring regular?").

1. **Reduction to a prime factor (Fisher–Snider).**  If `a` is not regular, Zorn gives a two-sided
   ideal `P` maximal with `a` not regular modulo `P`.  Then `T = R / P` is prime: if `x T y = 0` with
   `x, y ≠ 0`, the annihilator ideals `A = {t | t T y = 0} ∋ x` and `B = {t | A T t = 0} ∋ y` are
   nonzero with `A B = 0`; `ā` is regular modulo both (`ā − ā u ā ∈ A`, `ā − ā v ā ∈ B`), so with
   `z = u + v − u ā v` the element `w = ā − ā z ā` lies in `A ∩ B`; full left idempotence of the
   left V ring `T` writes `w = u' w` with `u' ∈ A`, hence `w ∈ A B = 0`, contradiction.
2. **A prime countable exchange left V ring has finite left uniform dimension.**  Exchange with
   `J = 0` puts a nonzero idempotent in every nonzero principal right ideal `c T`
   (`exists_idempotent_mem_mul`).  Given independent nonzero left ideals `Cₙ`, primeness and this
   fact build nonzero idempotents `fₙ ∈ cₙ T` with `cₙ ∈ Cₙ` and `fₙ₊₁ ∈ fₙ T`.  The left ideals
   `T(1 − fₙ)` increase and miss `1`; a maximal left ideal `M` containing all of them with `1 ∉ M`
   (V ring) gives a simple, injective, countable `S = T / M` with `fₙ ∉ M`, so every `Cₙ` acts
   nontrivially on `S`: `MaxRingIND.exists_injective_set_of_baer` gives `Set ℕ ↪ S`, impossible.
3. **Semisimplicity.**  `T` is left nonsingular (`SemiprimeMaxNonsingular`), so Goldie's theorem
   puts a regular element in every nonzero two-sided ideal, which is then `T` (Michler–Villamayor):
   `T` is a simple ring.  A uniform left ideal contains a nonzero idempotent `g`, and `T g` is
   minimal (any nonzero `B ≤ T g` contains an idempotent `g'`, and `T g ∩ T(1 − g') = 0` by
   uniformity forces `T g = B`).  A simple ring with a minimal left ideal is semisimple
   (Wedderburn–Artin), hence regular; so `ā` is regular in `T`: contradiction.

The final step is the direct argument of step 2 (rather than via Baccella, PAMS 103 (1988)), which needs exchange and countability but no maximal quotient ring.
-/

namespace VRingCountableExchange

open Function Goldie VRingCountableNonsingular

section Idempotent

variable {T : Type u} [Ring T]

/-- In an exchange left V ring every nonzero `c` has a nonzero idempotent in `T c`, and one in
`c T`. -/
theorem exists_idempotent_mem_mul (hV : P_75.left T) (hex : P_47 T) {c : T} (hc : c ≠ 0) :
    (∃ y : T, IsIdempotentElem (y * c) ∧ y * c ≠ 0) ∧
      ∃ w : T, IsIdempotentElem (c * w) ∧ c * w ≠ 0 := by
  obtain ⟨M, hM, -, hcM⟩ := exists_isMaximal_notMem_of_vRing hV ⊥ (a := c) (by simpa using hc)
  have htop : M ⊔ Ideal.span {c} = ⊤ := by
    refine hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hcM ?_)
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have h1 : (1 : T) ∈ M ⊔ Ideal.span {c} := htop ▸ Submodule.mem_top
  obtain ⟨m, hm, x, hx, hsum⟩ := Submodule.mem_sup.mp h1
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hex' := P_47.symmetric hex
  obtain ⟨r, s, hr, hs, hrs⟩ := hex' (MulOpposite.op (t * c)) (MulOpposite.op m)
    (by rw [← MulOpposite.op_add, add_comm, ← smul_eq_mul, hsum, MulOpposite.op_one])
  set y := r.unop * t with hy
  have hg : IsIdempotentElem (y * c) := by
    have := congrArg MulOpposite.unop hr.eq
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at this
    change y * c * (y * c) = y * c
    rw [hy, mul_assoc r.unop t c]
    exact this
  have hg0 : y * c ≠ 0 := by
    intro h0
    have h2 := congrArg MulOpposite.unop hrs
    simp only [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.unop_one] at h2
    have : r.unop * (t * c) = 0 := by rw [← mul_assoc, ← hy, h0]
    rw [this, zero_add] at h2
    apply hM.ne_top
    rw [Ideal.eq_top_iff_one, ← h2]
    exact M.mul_mem_left _ hm
  have key : y * c * y * c = y * c := by rw [mul_assoc (y * c) y c]; exact hg.eq
  refine ⟨⟨y, hg, hg0⟩, y * c * y, ?_, ?_⟩
  · change c * (y * c * y) * (c * (y * c * y)) = c * (y * c * y)
    calc c * (y * c * y) * (c * (y * c * y)) = c * (y * c * y * c) * (y * c * y) := by
          noncomm_ring
      _ = c * (y * c) * (y * c * y) := by rw [key]
      _ = c * (y * c * y * c) * y := by noncomm_ring
      _ = c * (y * c * y) := by rw [key]; noncomm_ring
  · intro h0
    apply hg0
    have h2 : c * (y * c * y * c) = 0 := by
      calc c * (y * c * y * c) = c * (y * c * y) * c := by noncomm_ring
        _ = 0 := by rw [h0, zero_mul]
    rw [key] at h2
    rw [← hg.eq, mul_assoc y c, h2, mul_zero]

end Idempotent

section Uniform

variable {T : Type u} [Ring T] [Countable T]

/-- **A prime countable exchange left V ring has finite left uniform dimension.** -/
theorem hasFiniteUniformDimension (hV : P_75.left T) (hex : P_47 T)
    (hprime : ∀ a b : T, (∀ r : T, a * r * b = 0) → a = 0 ∨ b = 0) :
    HasFiniteUniformDimension T T := by
  rintro ⟨C, hne, hind⟩
  have hnz : ∀ n, ∃ x ∈ C n, x ≠ 0 := fun n => (Submodule.ne_bot_iff _).mp (hne n)
  have step : ∀ n (f : T), IsIdempotentElem f → f ≠ 0 → ∃ c ∈ C (n + 1), ∃ w : T,
      IsIdempotentElem (c * w) ∧ c * w ≠ 0 ∧ f * (c * w) = c * w := by
    intro n f hf hf0
    obtain ⟨x, hx, hx0⟩ := hnz (n + 1)
    obtain ⟨t, ht⟩ : ∃ t, f * t * x ≠ 0 := by
      by_contra h
      push Not at h
      exact ((hprime f x h).elim hf0 hx0)
    obtain ⟨-, w, hw, hw0⟩ := exists_idempotent_mem_mul hV hex ht
    refine ⟨f * t * x, (C (n + 1)).smul_mem (f * t) hx, w, hw, hw0, ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hf.eq]
  choose c hc w hw hw0 hfw using step
  obtain ⟨x₀, hx₀, hx₀0⟩ := hnz 0
  obtain ⟨-, w₀, hw₀, hw₀0⟩ := exists_idempotent_mem_mul hV hex hx₀0
  let I := {f : T // IsIdempotentElem f ∧ f ≠ 0}
  let seq : ℕ → I := fun n => Nat.rec ⟨x₀ * w₀, hw₀, hw₀0⟩
    (fun n p => ⟨c n p.val p.property.1 p.property.2 * w n p.val p.property.1 p.property.2, hw _ _ _ _, hw0 _ _ _ _⟩) n
  let F : ℕ → T := fun n => (seq n).val
  have hFi : ∀ n, IsIdempotentElem (F n) := fun n => (seq n).property.1
  have hF0 : ∀ n, F n ≠ 0 := fun n => (seq n).property.2
  have hFF : ∀ n, F n * F (n + 1) = F (n + 1) := fun n => hfw _ _ _ _
  have hFC : ∀ n, ∃ y ∈ C n, ∃ v : T, F n = y * v := by
    intro n
    cases n with
    | zero => exact ⟨x₀, hx₀, w₀, rfl⟩
    | succ n => exact ⟨_, hc n _ _ _, _, rfl⟩
  let U : Ideal T := ⨆ n, Ideal.span {1 - F n}
  have hmono : Monotone fun n => Ideal.span {1 - F n} := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Ideal.span_singleton_le_iff_mem]
    have : 1 - F n = (1 - F n) * (1 - F (n + 1)) := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hFF n]; abel
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have h1U : (1 : T) ∉ U := by
    intro h1
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp h1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hn
    apply hF0 n
    have := congrArg (· * F n) hr
    simp only [one_mul] at this
    rw [mul_assoc, sub_mul, one_mul, (hFi n).eq, sub_self, mul_zero] at this
    exact this.symm
  obtain ⟨M, hM, hUM, h1M⟩ := exists_isMaximal_notMem_of_vRing hV U h1U
  let S := T ⧸ M
  have : IsSimpleModule T S := isSimpleModule_iff_isCoatom.mpr ((Ideal.isMaximal_def).mp hM)
  have : Countable S := (Submodule.mkQ_surjective M).countable
  have hB : Module.Baer T S := P75.baer_of_simple hV
  have hFM : ∀ n, F n ∉ M := by
    intro n hn
    apply h1M
    have : (1 : T) = F n + (1 - F n) := by abel
    rw [this]
    exact M.add_mem hn (hUM (Submodule.mem_iSup_of_mem n (Ideal.mem_span_singleton_self _)))
  have hwit : ∀ n, ∃ y ∈ C n, ∃ m : S, y • m ≠ 0 := by
    intro n
    obtain ⟨y, hy, v, hv⟩ := hFC n
    refine ⟨y, hy, Submodule.Quotient.mk v, ?_⟩
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← hv, Ne, Submodule.Quotient.mk_eq_zero]
    exact hFM n
  obtain ⟨G, hG⟩ := MaxRingIND.exists_injective_set_of_baer hB LinearMap.id
    (fun m => ⟨m, rfl⟩) C hind hwit
  exact false_of_injective G hG

end Uniform

section Semisimple

variable {T : Type u} [Ring T]

/-- In an exchange left V ring with a uniform left ideal, some `T g` (`g` a nonzero idempotent) is
a minimal left ideal. -/
theorem exists_isAtom (hV : P_75.left T) (hex : P_47 T) {U : Ideal T}
    (hU : IsUniformSubmodule U) : ∃ L : Ideal T, IsAtom L := by
  obtain ⟨c, hcU, hc0⟩ := (Submodule.ne_bot_iff _).mp hU.1
  obtain ⟨⟨y, hg, hg0⟩, -⟩ := exists_idempotent_mem_mul hV hex hc0
  set g := y * c with hgdef
  have hLU : Ideal.span {g} ≤ U := by
    rw [Ideal.span_singleton_le_iff_mem]; exact U.smul_mem y hcU
  refine ⟨Ideal.span {g}, ?_, fun B hB => ?_⟩
  · simpa [Ideal.span_singleton_eq_bot] using hg0
  by_contra hB0
  obtain ⟨b, hbB, hb0⟩ := (Submodule.ne_bot_iff _).mp hB0
  obtain ⟨⟨y', hg', hg'0⟩, -⟩ := exists_idempotent_mem_mul hV hex hb0
  set g' := y' * b
  have hg'B : g' ∈ B := B.smul_mem y' hbB
  apply hB.ne
  refine le_antisymm hB.le fun x hx => ?_
  -- `x (1 - g')` lies in `T g ∩ T (1 - g')`, which is zero by uniformity
  have hxB : x * g' ∈ B := B.smul_mem x hg'B
  have hdisj : Ideal.span {g'} ⊓ (Ideal.span {g} ⊓ Ideal.span {1 - g'}) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, -, hv2⟩
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hv1
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hv2
    have h1 : p * g' * g' = p * g' := by rw [mul_assoc, hg'.eq]
    have h2 : q * (1 - g') * g' = 0 := by rw [mul_assoc, sub_mul, one_mul, hg'.eq, sub_self,
      mul_zero]
    rw [← hq] at h1
    rw [Submodule.mem_bot, ← hq, ← h1, h2]
  have hg'ne : Ideal.span {g'} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hg'0
  have hzero : Ideal.span {g} ⊓ Ideal.span {1 - g'} = ⊥ := by
    by_contra hne
    exact hU.2 _ _ ((Ideal.span_singleton_le_iff_mem _).mpr
      (hLU (hB.le hg'B))) (inf_le_left.trans hLU) hg'ne hne hdisj
  have hx1 : x * (1 - g') ∈ Ideal.span {g} ⊓ Ideal.span {1 - g'} := by
    refine ⟨?_, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩
    rw [mul_sub, mul_one]
    exact sub_mem hx (hB.le hxB)
  rw [hzero, Submodule.mem_bot, mul_sub, mul_one, sub_eq_zero] at hx1
  rw [hx1]
  exact hxB

end Semisimple

section Main

variable {R : Type u} [Ring R]

/-- **Prime countable exchange left V rings are regular**: they are semisimple. -/
theorem isSemisimpleRing_of_prime [Countable R] [Nontrivial R] (hV : P_75.left R) (hex : P_47 R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) : IsSemisimpleRing R := by
  have hfud := hasFiniteUniformDimension hV hex hprime
  have hsemi := semiprime_of_prime hprime
  have hns : IsLeftNonsingular R :=
    SemiprimeMaxNonsingular.P_73_left_of_P_11_of_P_148_left_of_P_149 hsemi (T_387 hV) ‹_›
  have : IsSimpleRing R := by
    refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
    by_cases hI : I = ⊥
    · exact Or.inl hI
    right
    have hIr : ∀ a ∈ I.asIdeal, ∀ r : R, a * r ∈ I.asIdeal := fun a ha r => by
      rw [TwoSidedIdeal.mem_asIdeal] at ha ⊢; exact I.mul_mem_right a r ha
    have hI' : I.asIdeal ≠ ⊥ := by
      intro h
      apply hI
      ext x
      constructor
      · intro hx
        have : x ∈ I.asIdeal := TwoSidedIdeal.mem_asIdeal.mpr hx
        rw [h, Submodule.mem_bot] at this
        exact (TwoSidedIdeal.mem_bot _).mpr this
      · intro hx
        rw [TwoSidedIdeal.mem_bot] at hx
        rw [hx]; exact I.zero_mem
    obtain ⟨c, hcI, hc⟩ := exists_mem_nonZeroDivisors_of_isEssential hsemi hns hfud
      (isEssential_of_prime hprime hIr hI')
    exact (TwoSidedIdeal.one_mem_iff I).mp (TwoSidedIdeal.mem_asIdeal.mp
      (one_mem_of_leftRegular_of_vRing hV hIr hcI (mem_nonZeroDivisors_iff.mp hc).2))
  obtain ⟨U, -, hU⟩ := exists_isUniformSubmodule hfud (A := (⊤ : Ideal R)) top_ne_bot
  obtain ⟨L, hL⟩ := exists_isAtom hV hex hU
  have h31 := (IsSimpleRing.tfae (R := R)).out 3 1
  exact h31.mp ⟨L, hL⟩

/-- **A countable exchange left V ring is von Neumann regular** (left-handed form of
T_101091/T_101092). -/
theorem isVonNeumannRegular [Countable R] (hV : P_75.left R) (hex : P_47 R) :
    IsVonNeumannRegular R := by
  intro a
  by_contra ha
  push Not at ha
  -- Zorn: an ideal maximal with `a` not regular modulo it
  let 𝒮 : Set (TwoSidedIdeal R) := {I | ∀ x : R, a - a * x * a ∉ I}
  have h𝒮 : ⊥ ∈ 𝒮 := fun x hx => ha x (by rw [TwoSidedIdeal.mem_bot, sub_eq_zero] at hx; exact hx)
  obtain ⟨P, -, hPmax⟩ := zorn_le_nonempty₀ 𝒮 (fun ch hch hchain I hI => by
    refine ⟨TwoSidedIdeal.mk' (⋃ J ∈ ch, (J : Set R)) (Set.mem_iUnion₂.mpr ⟨I, hI, I.zero_mem⟩) ?_ ?_ ?_ ?_, ?_, ?_⟩
    · intro x y hx hy
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hx hy ⊢
      obtain ⟨J, hJ, hxJ⟩ := hx
      obtain ⟨K, hK, hyK⟩ := hy
      rcases hchain.total hJ hK with h | h
      · exact ⟨K, hK, K.add_mem (h hxJ) hyK⟩
      · exact ⟨J, hJ, J.add_mem hxJ (h hyK)⟩
    · intro x hx
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hx ⊢
      obtain ⟨J, hJ, hxJ⟩ := hx
      exact ⟨J, hJ, J.neg_mem hxJ⟩
    · intro x y hy
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hy ⊢
      obtain ⟨J, hJ, hyJ⟩ := hy
      exact ⟨J, hJ, J.mul_mem_left x y hyJ⟩
    · intro x y hx
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hx ⊢
      obtain ⟨J, hJ, hxJ⟩ := hx
      exact ⟨J, hJ, J.mul_mem_right x y hxJ⟩
    · intro x hx
      rw [TwoSidedIdeal.mem_mk'] at hx
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hx
      obtain ⟨J, hJ, hxJ⟩ := hx
      exact hch hJ x hxJ
    · intro J hJ x hx
      rw [TwoSidedIdeal.mem_mk']
      simp only [Set.mem_iUnion, SetLike.mem_coe]
      exact ⟨J, hJ, hx⟩) ⊥ h𝒮
  have hPS : P ∈ 𝒮 := hPmax.prop
  have hPtop : P ≠ ⊤ := fun h => hPS 0 (h ▸ TwoSidedIdeal.mem_top _)
  -- the quotient
  let T := P.ringCon.Quotient
  let π : R →+* T := P.ringCon.mk'
  have hπ : Surjective π := P.ringCon.mk'_surjective
  have hπ0 : ∀ r, π r = 0 ↔ r ∈ P := fun r => by
    rw [← map_zero π]
    change P.ringCon.toQuotient r = P.ringCon.toQuotient 0 ↔ _
    rw [RingCon.eq, TwoSidedIdeal.rel_iff, sub_zero]
  have : Countable T := hπ.countable
  have hVT : P_75.left T := MP_4_P_75 P hPtop hV
  have hexT : P_47 T := MP_4_P_47 P hPtop hex
  have : Nontrivial T := ⟨⟨π 1, π 0, fun h => hPtop ((TwoSidedIdeal.one_mem_iff P).mp
    ((hπ0 _).mp (by rw [map_one]; rw [map_one, map_zero] at h; exact h)))⟩⟩
  -- (i) `π a` is not regular
  have hnot : ∀ x : T, π a - π a * x * π a ≠ 0 := by
    intro x hx
    obtain ⟨x, rfl⟩ := hπ x
    rw [← map_mul, ← map_mul, ← map_sub, hπ0] at hx
    exact hPS x hx
  -- (ii) `π a` is regular modulo every nonzero two-sided ideal of `T`
  have hreg : ∀ A : TwoSidedIdeal T, A ≠ ⊥ → ∃ x : T, π a - π a * x * π a ∈ A := by
    intro A hA
    by_contra hcon
    push Not at hcon
    have hmem : TwoSidedIdeal.comap π A ∈ 𝒮 := fun x hx =>
      hcon (π x) (by rw [TwoSidedIdeal.mem_comap] at hx; simpa using hx)
    have hle : P ≤ TwoSidedIdeal.comap π A := fun x hx => by
      rw [TwoSidedIdeal.mem_comap, (hπ0 x).mpr hx]; exact A.zero_mem
    obtain ⟨t, htA, ht0⟩ : ∃ t ∈ A, t ≠ 0 := by
      by_contra h
      push Not at h
      exact hA (by ext t; rw [TwoSidedIdeal.mem_bot]; exact ⟨h t, fun h0 => h0 ▸ A.zero_mem⟩)
    obtain ⟨r, rfl⟩ := hπ t
    have heq := hPmax.eq_of_le hmem hle
    have : r ∈ P := by rw [heq, TwoSidedIdeal.mem_comap]; exact htA
    exact ht0 ((hπ0 r).mpr this)
  -- (iii) `T` is prime
  have hprime : ∀ x y : T, (∀ r : T, x * r * y = 0) → x = 0 ∨ y = 0 := by
    intro x y hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨hx0, hy0⟩ := hcon
    let A : TwoSidedIdeal T := TwoSidedIdeal.mk' {t | ∀ r, t * r * y = 0}
      (fun r => by simp) (fun {p q} hp hq r => by rw [add_mul, add_mul, hp r, hq r, add_zero])
      (fun {p} hp r => by rw [neg_mul, neg_mul, hp r, neg_zero])
      (fun {p q} hq r => by rw [mul_assoc, mul_assoc, ← mul_assoc q, hq r, mul_zero])
      (fun {p q} hp r => by rw [mul_assoc p, hp (q * r)])
    let B : TwoSidedIdeal T := TwoSidedIdeal.mk' {t | ∀ p ∈ A, ∀ r, p * r * t = 0}
      (fun p _ r => by simp) (fun {s s'} hs hs' p hp r => by rw [mul_add, hs p hp r,
        hs' p hp r, add_zero])
      (fun {s} hs p hp r => by rw [mul_neg, hs p hp r, neg_zero])
      (fun {s s'} hs' p hp r => by rw [← mul_assoc, mul_assoc p, hs' p hp (r * s)])
      (fun {s s'} hs p hp r => by rw [← mul_assoc, hs p hp r, zero_mul])
    have hxA : x ∈ A := by rw [TwoSidedIdeal.mem_mk']; exact hxy
    have hyB : y ∈ B := by rw [TwoSidedIdeal.mem_mk']; intro p hp r; rw [TwoSidedIdeal.mem_mk'] at hp; exact hp r
    have hA : A ≠ ⊥ := fun h => hx0 (by rw [h, TwoSidedIdeal.mem_bot] at hxA; exact hxA)
    have hB : B ≠ ⊥ := fun h => hy0 (by rw [h, TwoSidedIdeal.mem_bot] at hyB; exact hyB)
    obtain ⟨u, hu⟩ := hreg A hA
    obtain ⟨v, hv⟩ := hreg B hB
    set α := π a
    have hw1 : α - α * (u + v - u * α * v) * α = (α - α * u * α) * (1 - v * α) := by noncomm_ring
    have hw2 : α - α * (u + v - u * α * v) * α = (1 - α * u) * (α - α * v * α) := by noncomm_ring
    have hwA : α - α * (u + v - u * α * v) * α ∈ A := by
      rw [hw1]; exact A.mul_mem_right _ _ hu
    have hwB : α - α * (u + v - u * α * v) * α ∈ B := by
      rw [hw2]; exact B.mul_mem_left _ _ hv
    obtain ⟨u', hu'A, hu'⟩ := exists_mem_mul_self_of_vRing hVT (I := A.asIdeal)
      (fun p hp r => by
        rw [TwoSidedIdeal.mem_asIdeal] at hp ⊢; exact A.mul_mem_right p r hp)
      (TwoSidedIdeal.mem_asIdeal.mpr hwA)
    rw [TwoSidedIdeal.mem_asIdeal] at hu'A
    have hzero : u' * 1 * (α - α * (u + v - u * α * v) * α) = 0 := by
      have := hwB
      rw [TwoSidedIdeal.mem_mk'] at this
      exact this u' hu'A 1
    rw [mul_one, ← hu'] at hzero
    exact hnot _ hzero
  have := isSemisimpleRing_of_prime hVT hexT hprime
  obtain ⟨x, hx⟩ := isVonNeumannRegular_of_isSemisimpleRing T (π a)
  exact hnot x (by rw [← hx, sub_self])

/-- Countable ∧ exchange ∧ left V ⟹ von Neumann regular (T_101092). -/
theorem P_14_of_P_47_of_P_149_of_P_75_left (hex : P_47 R) (hc : P_149 R) (hV : P_75.left R) :
    P_14 R :=
  have : Countable R := hc
  isVonNeumannRegular hV hex

/-- Countable ∧ exchange ∧ right V ⟹ von Neumann regular (T_101091). -/
theorem P_14_of_P_47_of_P_149_of_P_75_right (hex : P_47 R) (hc : P_149 R) (hV : P_75.right R) :
    P_14 R :=
  (SymmetricRingProperty.symmetric_iff' R P_14).mpr (P_14_of_P_47_of_P_149_of_P_75_left (R := Rᵐᵒᵖ) (P_47.symmetric hex)
    (P_149.symmetric hc) hV)

end Main

end VRingCountableExchange

end DartLean
