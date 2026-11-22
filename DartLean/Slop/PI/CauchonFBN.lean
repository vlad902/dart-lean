module

public import DartLean.Slop.PI.PIRowenCenter
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.ChainConditions.GinnMoss

@[expose] public section

/-! # Cauchon's theorem: left Noetherian PI rings have DCC on left annihilators

**Theorem** (`CauchonFBN.stableMod_of_leftBoundedPrimes`; G. Cauchon, thèse, Orsay 1976,
Théorème II 7; K. R. Goodearl, R. B. Warfield, *An Introduction to Noncommutative Noetherian
Rings*, 2nd ed., Prop 9.9, read in the mirror).  Over a left Noetherian ring all of whose prime
factors are left bounded (*left FBN*), every Noetherian left module `M` has DCC on annihilators of
subsets: for every sequence `x₀, x₁, … ∈ M` the descending chain of left ideals
`ann {x₀,…,x_{k-1}}` stabilises.  We prove it *relative to a submodule* `B` (annihilators modulo
`B`), by Noetherian induction on `B`, which avoids quotient modules altogether.

**Theorem** (`CauchonFBN.leftBoundedPrimes_of_P_51`; McConnell–Robson, *Noncommutative Noetherian
Rings*, 13.6.6).  A left Noetherian PI ring is left FBN: for a prime `P`, an essential left ideal of
`R ⧸ P` contains a regular element `c` (Goldie), `c` satisfies a nontrivial relation
`∑ zⱼ cʲ = 0` with central `zⱼ` (Formanek's central coordinates, `PIRowen.exists_central_coords`),
and cancelling powers of `c` puts the lowest nonzero `zⱼ` into `R c`: a nonzero central element,
generating a nonzero two-sided ideal inside the left ideal.

Together: **left Noetherian ∧ PI ⟹ DCC on left annihilators ⟺ ACC on right annihilators**
(`CauchonFBN.P_89_right_of_P_64_left_of_P_51`).

The proof of the first theorem (simplified from Goodearl–Warfield 9.6–9.9: no uniform modules and
no Goldie rank are needed).  Suppose the annihilator chain modulo `B` is known to stabilise modulo
every `V > B`.  Pick `V > B` with `P = (B : V)` maximal; then `(B : V) = (B : B + R u)` for every
`u ∈ V ∖ B`, so `a R u ⊆ B ⟹ a ∈ P` (`V` is "torsionfree" over `R ⧸ P`), and `P` is prime.  Put
`I_k = (B : {x_j}_{j<k})`.  Modulo `V` the chain stops at some `n`, so `P · I_n ⊆ I_∞`.  If for
some `k ≥ n` with `I_{k+1} ⊊ I_k` every left ideal `C ≤ I_k` with `C ∩ I_{k+1} ⊆ I_∞` lies in
`I_∞`, then for `y ∈ I_k ∖ I_{k+1}` the left ideal `{s | s y ∈ I_{k+1}}` is essential modulo `P`;
boundedness gives `a ∉ P` with `a R y ⊆ I_{k+1}`, so `a R (y x_k) ⊆ B` with `y x_k ∈ V ∖ B`, a
contradiction.  Otherwise we get such `C_k ⊄ I_∞` at every strict step, and the sums
`C_n + … + C_m` strictly increase at every strict step, so left Noetherianity bounds the strict
steps.
-/

universe u v

namespace DartLean

namespace CauchonFBN

open P51

/-! ### Left boundedness modulo primes -/

/-- `R` is **left bounded modulo primes** (with left Noetherian: *left FBN*): for every proper
prime two-sided ideal `P` (elementwise primeness), every left ideal `E ⊇ P` that is essential
modulo `P` contains `a R` for some `a ∉ P` (i.e. contains a two-sided ideal not inside `P`). -/
def LeftBoundedPrimes (R : Type u) [Ring R] : Prop :=
  ∀ P : Ideal R, (∀ a b : R, a ∈ P → a * b ∈ P) → (1 : R) ∉ P →
    (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
    ∀ E : Ideal R, P ≤ E → (∀ J : Ideal R, (∃ j ∈ J, j ∉ P) → ∃ j ∈ J, j ∈ E ∧ j ∉ P) →
    ∃ a ∉ P, ∀ r : R, a * r ∈ E

/-! ### Cauchon's theorem for Noetherian modules -/

section Cauchon

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Annihilator chains **modulo `B`** stabilise: for every sequence `x` there is `n` with
`(B : {x_j}_{j<n}) ⊆ (B : {x_j}_j)`. -/
def StableMod (B : Submodule R M) : Prop :=
  ∀ x : ℕ → M, ∃ n, ∀ r : R, (∀ j < n, r • x j ∈ B) → ∀ j, r • x j ∈ B

/-- The colon left ideal `(B : V) = {r | r V ⊆ B}`. -/
def colon (B V : Submodule R M) : Ideal R where
  carrier := {r | ∀ v ∈ V, r • v ∈ B}
  add_mem' ha hb v hv := by rw [add_smul]; exact B.add_mem (ha v hv) (hb v hv)
  zero_mem' v _ := by rw [zero_smul]; exact B.zero_mem
  smul_mem' c r hr v hv := by
    rw [smul_eq_mul, mul_smul]; exact B.smul_mem c (hr v hv)

theorem mem_colon {B V : Submodule R M} {r : R} : r ∈ colon B V ↔ ∀ v ∈ V, r • v ∈ B :=
  Iff.rfl

/-- A submodule `V > B` whose colon ideal is maximal: it is "torsionfree" over `R ⧸ (B : V)`. -/
theorem exists_torsionfree [IsNoetherianRing R] {B : Submodule R M} (hB : B ≠ ⊤) :
    ∃ V : Submodule R M, B < V ∧
      ∀ u ∈ V, u ∉ B → ∀ a : R, (∀ r : R, (a * r) • u ∈ B) → a ∈ colon B V := by
  have hwf : WellFoundedGT (Ideal R) := Goldie.wellFoundedGT_submodule_of_isNoetherianRing ‹_›
  obtain ⟨I, ⟨V, hBV, rfl⟩, hmax⟩ := (wellFounded_gt (α := Ideal R)).has_min
    {I : Ideal R | ∃ V : Submodule R M, B < V ∧ I = colon B V} ⟨_, ⊤, lt_top_iff_ne_top.mpr hB, rfl⟩
  refine ⟨V, hBV, fun u hu huB a ha => ?_⟩
  set V' : Submodule R M := B ⊔ Submodule.span R {u}
  have hBV' : B < V' := lt_of_le_of_ne le_sup_left fun h =>
    huB (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
  have hle : colon B V ≤ colon B V' := by
    intro r hr v hv
    exact hr v (sup_le hBV.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) hv)
  have heq : colon B V' = colon B V := by
    by_contra hne
    exact hmax _ ⟨V', hBV', rfl⟩ (lt_of_le_of_ne hle (Ne.symm hne))
  rw [← heq]
  intro w hw
  obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_add, smul_smul]
  exact B.add_mem (B.smul_mem a hb) (by simpa using ha s)

/-- **Cauchon's theorem** (relative form): over a left Noetherian ring that is left bounded modulo
primes, annihilator chains of a Noetherian module stabilise modulo every submodule. -/
theorem stableMod_of_leftBoundedPrimes [IsNoetherianRing R] (hbd : LeftBoundedPrimes R)
    [IsNoetherian R M] (B : Submodule R M) : StableMod B := by
  classical
  induction B using WellFoundedGT.induction with
  | _ B IH =>
  by_cases hBtop : B = ⊤
  · exact fun x => ⟨0, fun r _ j => hBtop ▸ Submodule.mem_top⟩
  obtain ⟨V, hBV, htf⟩ := exists_torsionfree hBtop
  set P := colon B V with hPdef
  -- `P` is a proper prime two-sided ideal
  have hP2 : ∀ a b : R, a ∈ P → a * b ∈ P := fun a b ha v hv => by
    rw [mul_smul]; exact ha _ (V.smul_mem b hv)
  have hP1 : (1 : R) ∉ P := fun h => by
    obtain ⟨v, hv, hvB⟩ := IsConcreteLE.exists_of_lt hBV
    exact hvB (by simpa using h v hv)
  have hPprime : ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P := by
    intro a b hab
    by_cases hb : b ∈ P
    · exact Or.inr hb
    left
    obtain ⟨v, hv, hbv⟩ : ∃ v ∈ V, b • v ∉ B := by
      by_contra h; push Not at h; exact hb h
    refine htf _ (V.smul_mem b hv) hbv a fun r => ?_
    rw [smul_smul]
    exact hab r v hv
  intro x
  obtain ⟨n, hn⟩ := IH V hBV x
  -- the chain `I k = (B : {x_j}_{j<k})` and its intersection
  let I : ℕ → Ideal R := fun k =>
    { carrier := {r | ∀ j < k, r • x j ∈ B}
      add_mem' := fun ha hb j hj => by rw [add_smul]; exact B.add_mem (ha j hj) (hb j hj)
      zero_mem' := fun j _ => by rw [zero_smul]; exact B.zero_mem
      smul_mem' := fun c r hr j hj => by
        rw [smul_eq_mul, mul_smul]; exact B.smul_mem c (hr j hj) }
  let Iinf : Ideal R :=
    { carrier := {r | ∀ j, r • x j ∈ B}
      add_mem' := fun ha hb j => by rw [add_smul]; exact B.add_mem (ha j) (hb j)
      zero_mem' := fun j => by rw [zero_smul]; exact B.zero_mem
      smul_mem' := fun c r hr j => by
        rw [smul_eq_mul, mul_smul]; exact B.smul_mem c (hr j) }
  have memI : ∀ {k r}, r ∈ I k ↔ ∀ j < k, r • x j ∈ B := Iff.rfl
  have memIinf : ∀ {r}, r ∈ Iinf ↔ ∀ j, r • x j ∈ B := Iff.rfl
  have hIanti : ∀ {k l}, k ≤ l → I l ≤ I k := fun hkl r hr j hj => hr j (by omega)
  have hInf_le : ∀ k, Iinf ≤ I k := fun k r hr j _ => hr j
  -- `P · I n ⊆ I∞`
  have hPI : ∀ p ∈ P, ∀ y ∈ I n, p * y ∈ Iinf := by
    intro p hp y hy j
    rw [mul_smul]
    exact hp _ (hn y (fun j hj => hBV.le (hy j hj)) j)
  -- the key step: an essential-type situation at a strict step contradicts boundedness
  have key : ∀ k, n ≤ k →
      (∀ C : Ideal R, C ≤ I k → C ⊓ I (k + 1) ≤ Iinf → C ≤ Iinf) → I k ≤ I (k + 1) := by
    intro k hk hC
    by_contra hlt
    obtain ⟨y, hyk, hyk1⟩ := IsConcreteLE.not_le_iff_exists.mp hlt
    have hyn : y ∈ I n := hIanti hk hyk
    let E : Ideal R :=
      { carrier := {s | s * y ∈ I (k + 1)}
        add_mem' := fun ha hb => by
          simp only [Set.mem_ofPred_eq, add_mul] at *; exact (I (k + 1)).add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun c r hr => by
          simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc] at *
          exact (I (k + 1)).smul_mem c hr }
    have memE : ∀ {s}, s ∈ E ↔ s * y ∈ I (k + 1) := Iff.rfl
    have hPE : P ≤ E := fun p hp => memE.mpr (hInf_le _ (hPI p hp y hyn))
    have hess : ∀ J : Ideal R, (∃ j ∈ J, j ∉ P) → ∃ j ∈ J, j ∈ E ∧ j ∉ P := by
      rintro J ⟨j₀, hj₀, hj₀P⟩
      let C : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R y) J
      have memC : ∀ {c}, c ∈ C ↔ ∃ j ∈ J, j * y = c := by
        intro c
        simp only [C, Submodule.mem_map, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      by_cases hCI : C ⊓ I (k + 1) ≤ Iinf
      · have hCk : C ≤ I k := fun c hc => by
          obtain ⟨j, -, rfl⟩ := memC.mp hc
          exact (I k).smul_mem j hyk
        exact ⟨j₀, hj₀, memE.mpr (hInf_le _ (hC C hCk hCI (memC.mpr ⟨j₀, hj₀, rfl⟩))), hj₀P⟩
      · obtain ⟨c, ⟨hcC, hcI⟩, hcinf⟩ := IsConcreteLE.not_le_iff_exists.mp hCI
        obtain ⟨j, hj, rfl⟩ := memC.mp hcC
        exact ⟨j, hj, memE.mpr hcI, fun hjP => hcinf (hPI j hjP y hyn)⟩
    obtain ⟨a, haP, ha⟩ := hbd P hP2 hP1 hPprime E hPE hess
    -- `u = y • x k ∈ V ∖ B` is killed by `a R` modulo `B`
    have huV : y • x k ∈ V := hn y (fun j hj => hBV.le (hyk j (by omega))) k
    have huB : y • x k ∉ B := by
      intro hB'
      refine hyk1 fun j hj => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hyk j hj
      · exact hB'
    refine haP (htf _ huV huB a fun r => ?_)
    rw [smul_smul]
    exact (memE.mp (ha r)) k (Nat.lt_succ_self k)
  -- choose the witnesses `D k`
  let D : ℕ → Ideal R := fun k =>
    if h : ∃ C : Ideal R, C ≤ I k ∧ C ⊓ I (k + 1) ≤ Iinf ∧ ¬ C ≤ Iinf then h.choose else ⊥
  have hD1 : ∀ k, D k ≤ I k := fun k => by
    simp only [D]; split_ifs with h
    · exact h.choose_spec.1
    · exact bot_le
  have hD2 : ∀ k, D k ⊓ I (k + 1) ≤ Iinf := fun k => by
    simp only [D]; split_ifs with h
    · exact h.choose_spec.2.1
    · exact inf_le_left.trans bot_le
  let G : ℕ → Ideal R := fun m => Nat.rec ⊥ (fun k Gk => Gk ⊔ D k) m
  have hGsucc : ∀ m, G (m + 1) = G m ⊔ D m := fun _ => rfl
  have hGI : ∀ m, G m ⊓ I m ≤ Iinf := by
    intro m
    induction m with
    | zero => exact inf_le_left.trans (by simp [G])
    | succ m ih =>
      rintro z ⟨hzG, hzI⟩
      rw [hGsucc] at hzG
      obtain ⟨g, hg, d, hd, rfl⟩ := Submodule.mem_sup.mp hzG
      have hdm : d ∈ I m := hD1 m hd
      have hgm : g ∈ I m := by
        have := (I m).sub_mem (hIanti (Nat.le_succ m) hzI) hdm
        simpa using this
      have hgInf : g ∈ Iinf := ih ⟨hg, hgm⟩
      have hd1 : d ∈ I (m + 1) := by
        have := (I (m + 1)).sub_mem hzI (hInf_le _ hgInf)
        simpa using this
      exact Iinf.add_mem hgInf (hD2 m ⟨hd, hd1⟩)
  have hGmono : Monotone G := monotone_nat_of_le_succ fun m => by
    rw [hGsucc]; exact le_sup_left
  have hwf : WellFoundedGT (Ideal R) := Goldie.wellFoundedGT_submodule_of_isNoetherianRing ‹_›
  obtain ⟨N, hN⟩ := hwf.monotone_chain_condition ⟨G, hGmono⟩
  have hstep : ∀ m, max N n ≤ m → I m ≤ I (m + 1) := by
    intro m hm
    refine key m (le_of_max_le_right hm) fun C hCk hCI => ?_
    by_contra hCinf
    have hex : ∃ C : Ideal R, C ≤ I m ∧ C ⊓ I (m + 1) ≤ Iinf ∧ ¬ C ≤ Iinf := ⟨C, hCk, hCI, hCinf⟩
    have hDm : D m = hex.choose := dite_eq_left hex
    have hDG : D m ≤ G m := by
      have h1 : G N = G (m + 1) := hN (m + 1) (by omega)
      have h2 : G N = G m := hN m (le_of_max_le_left hm)
      have : D m ≤ G (m + 1) := by rw [hGsucc]; exact le_sup_right
      rwa [← h1, h2] at this
    exact hex.choose_spec.2.2 (hDm ▸ (le_inf hDG (hD1 m)).trans (hGI m))
  refine ⟨max N n, fun r hr j => ?_⟩
  have hall : ∀ l, I (max N n) ≤ I (max N n + l) := by
    intro l
    induction l with
    | zero => exact le_rfl
    | succ l ih => exact ih.trans (hstep _ (Nat.le_add_right _ _))
  exact hall (j + 1) hr j (by omega)

/-- **DCC on left annihilators ⟹ ACC on right annihilators**: if annihilator chains of `R` itself
stabilise, `R` has ACC on right annihilators (`P_89.right`). -/
theorem P_89_right_of_stableMod (h : StableMod (⊥ : Submodule R R)) : P_89.right R := by
  intro f hann hmono
  by_contra hcon
  push Not at hcon
  choose a ha haf using fun n => Set.not_subset.mp (hcon n)
  -- `a n ∈ f (n+1) ∖ f n`; `f n` is the right annihilator of `X n`
  choose X hX using hann
  obtain ⟨n, hn⟩ := h fun k => (a k).unop
  -- some `y ∈ X n` does not kill `a n`
  have : ∃ y ∈ X n, a n * y ≠ 0 := by
    by_contra hh
    push Not at hh
    exact haf n (by rw [hX n]; exact hh)
  obtain ⟨y, hy, hya⟩ := this
  refine hya (MulOpposite.unop_injective ?_)
  have hmem : ∀ j < n, y.unop • (a j).unop ∈ (⊥ : Submodule R R) := by
    intro j hj
    have hfj : a j ∈ f n := by
      have hle : ∀ k l, k ≤ l → f k ⊆ f l := fun k l hkl => by
        induction hkl with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (hmono _)
      exact hle (j + 1) n hj (ha j)
    rw [hX n] at hfj
    have := congrArg MulOpposite.unop (hfj y hy)
    simpa [smul_eq_mul] using this
  have := hn y.unop hmem n
  simpa [smul_eq_mul] using this

end Cauchon

/-! ### Left Noetherian PI rings are left bounded modulo primes -/

section PI

variable {S : Type u} [Ring S]

/-- The centre of a prime ring has no zero divisors. -/
theorem noZeroDivisors_center (h9 : P_9 S) : NoZeroDivisors (Subring.center S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hab' : (a : S) * b = 0 := congrArg Subtype.val hab
    rcases h9 (a : S) (b : S) (fun r => by
      rw [mul_assoc, Subring.mem_center_iff.mp b.property r, ← mul_assoc, hab', zero_mul]) with
      h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- **Central relations in a prime PI ring** (Posner–Formanek, elementary form): every `x`
satisfies `∑_{j ≤ t} zⱼ xʲ = 0` with central `zⱼ`, not all zero. -/
theorem exists_central_relation [Nontrivial S] (h9 : P_9 S) (hpi : P_51 S) (x : S) :
    ∃ t, ∃ z : Fin (t + 1) → S, (∀ j, z j ∈ Subring.center S) ∧ (∃ j, z j ≠ 0) ∧
      ∑ j : Fin (t + 1), z j * x ^ (j : ℕ) = 0 := by
  classical
  have hR : P_11 S := Goldie.semiprime_of_prime h9
  have : NoZeroDivisors (Subring.center S) := noZeroDivisors_center h9
  have : IsDomain (Subring.center S) := NoZeroDivisors.to_isDomain _
  obtain ⟨t, c, v, φ, hc0, hcZ, hφZ, hcs⟩ := PIRowen.exists_central_coords hR hpi
  let A : Matrix (Fin (t + 1)) (Fin (t + 1)) (Subring.center S) := fun i j =>
    if h : (i : ℕ) < t then ⟨φ (x ^ (j : ℕ)) ⟨i, h⟩, hφZ _ _⟩ else 0
  have hdet : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (Fin.last t) fun j => by simp [A]
  obtain ⟨z, hz0, hAz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨t, fun j => (z j : S), fun j => (z j).property, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hz0 (funext fun j => Subtype.ext (h j))
  · have hrow : ∀ i : Fin t, ∑ j : Fin (t + 1), φ (x ^ (j : ℕ)) i * (z j : S) = 0 := by
      intro i
      have := congrArg (fun q : Subring.center S => (q : S)) (congrFun hAz ⟨i, by omega⟩)
      simpa [Matrix.mulVec, dotProduct, A, i.isLt] using this
    have hzc : ∀ j (q : S), (z j : S) * q = q * (z j : S) := fun j q =>
      (Subring.mem_center_iff.mp (z j).property q).symm
    have key : c * ∑ j : Fin (t + 1), (z j : S) * x ^ (j : ℕ) = 0 := by
      calc c * ∑ j : Fin (t + 1), (z j : S) * x ^ (j : ℕ)
          = ∑ j : Fin (t + 1), (z j : S) * (c * x ^ (j : ℕ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, ← mul_assoc, Subring.mem_center_iff.mp hcZ]
        _ = ∑ j : Fin (t + 1), ∑ i, φ (x ^ (j : ℕ)) i * (z j : S) * v i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcs, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, hzc]
        _ = ∑ i, (∑ j : Fin (t + 1), φ (x ^ (j : ℕ)) i * (z j : S)) * v i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
        _ = 0 := by simp [hrow]
    rcases h9 c _ (fun r => by
      rw [(Subring.mem_center_iff.mp hcZ r).symm, mul_assoc, key, mul_zero]) with h | h
    · exact absurd h hc0
    · exact h

/-- Cancelling powers of a right-regular `c` in a central relation puts a nonzero central element
into `S c`. -/
theorem exists_central_mem_mul (c : S) (hc : ∀ y : S, y * c = 0 → y = 0) :
    ∀ (t : ℕ) (z : Fin (t + 1) → S), (∀ j, z j ∈ Subring.center S) → (∃ j, z j ≠ 0) →
      ∑ j : Fin (t + 1), z j * c ^ (j : ℕ) = 0 →
      ∃ w ∈ Subring.center S, w ≠ 0 ∧ ∃ s, w = s * c := by
  intro t
  induction t with
  | zero =>
    intro z hz hne hsum
    obtain ⟨j, hj⟩ := hne
    refine ⟨z 0, hz 0, ?_, 0, ?_⟩
    · rwa [Fin.fin_one_eq_zero j] at hj
    · simpa using hsum
  | succ t ih =>
    intro z hz hne hsum
    rw [Fin.sum_univ_succ] at hsum
    have htail : ∑ i : Fin (t + 1), z i.succ * c ^ ((i.succ : Fin (t + 2)) : ℕ)
        = (∑ i : Fin (t + 1), z i.succ * c ^ (i : ℕ)) * c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ, mul_assoc]
    rw [htail] at hsum
    by_cases h0 : z 0 = 0
    · rw [h0, zero_mul, zero_add] at hsum
      refine ih (fun i => z i.succ) (fun i => hz _) ?_ (by simpa using hc _ hsum)
      obtain ⟨j, hj⟩ := hne
      induction j using Fin.cases with
      | zero => exact absurd h0 hj
      | succ i => exact ⟨i, hj⟩
    · refine ⟨z 0, hz 0, h0, -(∑ i : Fin (t + 1), z i.succ * c ^ (i : ℕ)), ?_⟩
      simpa using eq_neg_of_add_eq_zero_left hsum

/-- **A prime left Noetherian PI ring is left bounded**: every essential left ideal contains a
nonzero central element. -/
theorem exists_central_mem_of_isEssential [Nontrivial S] [IsNoetherianRing S] (h9 : P_9 S)
    (hpi : P_51 S) {E : Ideal S} (hE : IsEssential E) :
    ∃ w ∈ E, w ≠ 0 ∧ w ∈ Subring.center S := by
  obtain ⟨c, hcE, hc⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    (Goldie.semiprime_of_prime h9) ‹_› hE
  obtain ⟨t, z, hz, hne, hsum⟩ := exists_central_relation h9 hpi c
  obtain ⟨w, hwZ, hw0, s, rfl⟩ :=
    exists_central_mem_mul c (mem_nonZeroDivisors_iff.mp hc).2 t z hz hne hsum
  exact ⟨s * c, E.smul_mem s hcE, hw0, hwZ⟩

/-- **A left Noetherian PI ring is left bounded modulo primes** (McConnell–Robson 13.6.6). -/
theorem leftBoundedPrimes_of_P_51 {R : Type u} [Ring R] [IsNoetherianRing R] (hpi : P_51 R) :
    LeftBoundedPrimes R := by
  intro P hP2 hP1 hPprime E hPE hess
  have : P.IsTwoSided := ⟨fun b ha => hP2 _ b ha⟩
  set f := Ideal.Quotient.mk P
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hf0 : ∀ {a}, f a = 0 ↔ a ∈ P := Ideal.Quotient.eq_zero_iff_mem
  have : Nontrivial (R ⧸ P) := ⟨⟨0, 1, fun h => hP1 (hf0.mp (by rw [map_one]; exact h.symm))⟩⟩
  have : IsNoetherianRing (R ⧸ P) := DartLean.GinnMoss.isNoetherianRing_quotient P
  have h9 : P_9 (R ⧸ P) := by
    intro a' b' hab
    obtain ⟨a, rfl⟩ := hf a'
    obtain ⟨b, rfl⟩ := hf b'
    rcases hPprime a b (fun r => hf0.mp (by rw [map_mul, map_mul]; exact hab (f r))) with h | h
    · exact Or.inl (hf0.mpr h)
    · exact Or.inr (hf0.mpr h)
  have hpi' : P_51 (R ⧸ P) := P51.P_51_of_surjective f hf hpi
  -- the image of `E`
  let E' : Ideal (R ⧸ P) :=
    { carrier := f '' E
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, E.add_mem ha hb, map_add f a b⟩
      zero_mem' := ⟨0, E.zero_mem, map_zero f⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        obtain ⟨c, rfl⟩ := hf c
        exact ⟨c * a, E.smul_mem c ha, map_mul f c a⟩ }
  have memE' : ∀ {r : R}, f r ∈ E' ↔ r ∈ E := by
    intro r
    refine ⟨?_, fun h => ⟨r, h, rfl⟩⟩
    rintro ⟨e, he, hfe⟩
    have : r - e ∈ P := hf0.mp (by rw [map_sub, hfe, sub_self])
    simpa using E.add_mem (hPE this) he
  have hE' : IsEssential E' := by
    intro K hK
    obtain ⟨k', hk'K, hk'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    let J : Ideal R :=
      { carrier := {r | f r ∈ K}
        add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_add]; exact K.add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun c r hr => by
          simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul]; exact K.smul_mem (f c) hr }
    obtain ⟨k, rfl⟩ := hf k'
    obtain ⟨j, hjJ, hjE, hjP⟩ := hess J ⟨k, hk'K, fun h => hk'0 (hf0.mpr h)⟩
    intro hbot
    have : f j ∈ E' ⊓ K := ⟨memE'.mpr hjE, hjJ⟩
    rw [hbot] at this
    exact hjP (hf0.mp this)
  obtain ⟨w, hwE, hw0, hwZ⟩ := exists_central_mem_of_isEssential h9 hpi' hE'
  obtain ⟨a, rfl⟩ := hf w
  refine ⟨a, fun h => hw0 (hf0.mpr h), fun r => memE'.mp ?_⟩
  rw [map_mul, ← Subring.mem_center_iff.mp hwZ (f r)]
  exact E'.smul_mem (f r) hwE

end PI

/-- **Cauchon + McConnell–Robson 13.6.6**: a left Noetherian PI ring has DCC on left annihilators,
equivalently ACC on right annihilators. -/
theorem P_89_right_of_P_64_left_of_P_51 {R : Type u} [Ring R] (h64 : P_64.left R)
    (h51 : P_51 R) : P_89.right R := by
  have : IsNoetherianRing R := h64
  have : IsNoetherian R R := this
  exact P_89_right_of_stableMod (stableMod_of_leftBoundedPrimes (leftBoundedPrimes_of_P_51 h51) ⊥)

end CauchonFBN

end DartLean
