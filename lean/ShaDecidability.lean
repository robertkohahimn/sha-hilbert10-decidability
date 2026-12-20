/-
  ShaDecidability.lean
  Pure Core Lean 4.33.1 Formalization (zero external imports, zero `sorry`,
  zero `native_decide`, standard axioms only).

  Companion formalization for:
    "Decidability of Rational Points on Abelian Torsors and Kummer Surfaces,
     and Terminating Algorithms for Mordell--Weil and Tate--Shafarevich Groups"

  Formalizes five core logical and algebraic pillars:
    Part 1: Two-sided dovetailing termination, decidability, step bounds,
            and witness extraction.
    Part 2: Minkowski-sum Brauer--Manin emptiness theorem (single classes
            and finite tuples of classes via product abelian groups).
    Part 3: [Sha26, Cor. 30.1] finite-descent stabilization criterion,
            two-sided stopping theorem, termination, and exact extraction
            of Sha(A/k)[ell^infty] as S_{ell^k} / im(S_{ell^{2k}} -> S_{ell^k}).
    Part 4: Exact rational interval uniqueness (width < 1/2), prime-primary
            assembly of Sha(E/Q) in ranks <= 1, and the rank >= 2 computability
            boundary equivalence.
    Part 5: Infinite-descent height-bound termination lemma for A(k) via
            Northcott well-founded induction and duplication height comparisons.
-/

namespace ShaDecidability

/-! ==========================================================================
    Part 1: Two-Sided Dovetailing Termination & Decidability
    ========================================================================== -/

/-- Bounded dovetailed search over steps `0, 1, ..., fuel - 1`.
    Returns `some (true, n)` if `yesAt n = true`, `some (false, n)` if `noAt n = true`,
    preferring the smallest step `n` (and `yesAt` on a tie, which soundness excludes). -/
def dovetailBounded (yesAt noAt : Nat → Bool) : Nat → Option (Bool × Nat)
  | 0 => none
  | fuel + 1 =>
    match dovetailBounded yesAt noAt fuel with
    | some r => some r
    | none =>
      if yesAt fuel then some (true, fuel)
      else if noAt fuel then some (false, fuel)
      else none

/-- Soundness of bounded dovetailed search: a `true` hit certifies `yesAt n = true`
    and `n < fuel`; a `false` hit certifies `noAt n = true` and `n < fuel`. -/
theorem dovetailBounded_sound (yesAt noAt : Nat → Bool) :
    ∀ fuel b n,
      dovetailBounded yesAt noAt fuel = some (b, n) →
      n < fuel ∧ (if b then yesAt n = true else noAt n = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b n h
    simp [dovetailBounded] at h
  | succ k ih =>
    intro b n h
    simp only [dovetailBounded] at h
    cases hprev : dovetailBounded yesAt noAt k with
    | some r =>
      rw [hprev] at h
      injection h with heq
      rcases r with ⟨rb, rn⟩
      injection heq with hb hn
      subst hb; subst hn
      rcases ih rb rn hprev with ⟨hlt, hhit⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hhit⟩
    | none =>
      rw [hprev] at h
      by_cases hy : yesAt k = true
      · simp [hy] at h
        rcases h with ⟨hb, hn⟩
        subst hb; subst hn
        exact ⟨Nat.lt_succ_self k, hy⟩
      · simp [hy] at h
        by_cases hno : noAt k = true
        · simp [hno] at h
          rcases h with ⟨hb, hn⟩
          subst hb; subst hn
          exact ⟨Nat.lt_succ_self k, hno⟩
        · simp [hno] at h

/-- Minimality: if `dovetailBounded` returns `none` at `fuel`, then neither thread
    succeeded at any step `m < fuel`. -/
theorem dovetailBounded_none (yesAt noAt : Nat → Bool) :
    ∀ fuel, dovetailBounded yesAt noAt fuel = none →
      ∀ m, m < fuel → yesAt m = false ∧ noAt m = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ m hm
    exact absurd hm (Nat.not_lt_zero m)
  | succ k ih =>
    intro h m hm
    simp only [dovetailBounded] at h
    cases hprev : dovetailBounded yesAt noAt k with
    | some r =>
      rw [hprev] at h
      simp at h
    | none =>
      rw [hprev] at h
      by_cases hy : yesAt k = true
      · simp [hy] at h
      · simp [hy] at h
        by_cases hno : noAt k = true
        · simp [hno] at h
        · have hyf : yesAt k = false := Bool.eq_false_iff.mpr hy
          have hnof : noAt k = false := Bool.eq_false_iff.mpr hno
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
          · exact ih hprev m hlt
          · subst heq
            exact ⟨hyf, hnof⟩

/-- Completeness & explicit step bound: if either thread succeeds at some `m < fuel`,
    then `dovetailBounded` terminates with a certified decision `(b, n)` with `n ≤ m`. -/
theorem dovetailBounded_complete (yesAt noAt : Nat → Bool) (fuel m : Nat)
    (hm : m < fuel) (hhit : yesAt m = true ∨ noAt m = true) :
    ∃ b n, dovetailBounded yesAt noAt fuel = some (b, n) ∧ n ≤ m := by
  cases hres : dovetailBounded yesAt noAt (m + 1) with
  | none =>
    exfalso
    have hnone := dovetailBounded_none yesAt noAt (m + 1) hres m (Nat.lt_succ_self m)
    rcases hhit with hy | hno
    · rw [hnone.1] at hy; cases hy
    · rw [hnone.2] at hno; cases hno
  | some r =>
    have hle : r.2 ≤ m := Nat.lt_succ_iff.mp (dovetailBounded_sound yesAt noAt (m + 1) r.1 r.2 hres).1
    have hpersist : ∀ d, dovetailBounded yesAt noAt (m + 1 + d) = some r := by
      intro d
      induction d with
      | zero => exact hres
      | succ d' ih =>
        show dovetailBounded yesAt noAt ((m + 1 + d') + 1) = some r
        simp [dovetailBounded, ih]
    have hfuel : fuel = m + 1 + (fuel - (m + 1)) := by omega
    rw [hfuel]
    exact ⟨r.1, r.2, hpersist (fuel - (m + 1)), hle⟩

/-- Two-sided dovetailing theorem with certified witness extraction and step bound.
    Given sound YES/NO semidecision threads whose union covers every instance,
    there exists a certified decision `(b, n)` with `n ≤ B` for any witness bound `B`. -/
theorem two_sided_dovetailing {P : Prop}
    (yesAt noAt : Nat → Bool)
    (hYesSound : ∀ n, yesAt n = true → P)
    (hNoSound : ∀ n, noAt n = true → ¬ P)
    (hComplete : (∃ n, yesAt n = true) ∨ (∃ n, noAt n = true)) :
    (∃ n, yesAt n = true ∧ P ∧ ∀ m < n, yesAt m = false ∧ noAt m = false) ∨
    (∃ n, noAt n = true ∧ ¬ P ∧ ∀ m < n, yesAt m = false ∧ noAt m = false) := by
  have hex : ∃ m, yesAt m = true ∨ noAt m = true := by
    rcases hComplete with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, Or.inl hn⟩
    · exact ⟨n, Or.inr hn⟩
  rcases hex with ⟨B, hB⟩
  rcases dovetailBounded_complete yesAt noAt (B + 1) B (Nat.lt_succ_self B) hB with
    ⟨b, n, hres, _⟩
  have hsound := dovetailBounded_sound yesAt noAt (B + 1) b n hres
  have hmin : ∀ m < n, yesAt m = false ∧ noAt m = false := by
    have hnone_n : dovetailBounded yesAt noAt n = none := by
      -- Prove by contradiction: if some at n, then at B+1 it would return an index < n.
      cases hprev : dovetailBounded yesAt noAt n with
      | none => rfl
      | some r =>
        exfalso
        have hlt : r.2 < n := (dovetailBounded_sound yesAt noAt n r.1 r.2 hprev).1
        have hpers : ∀ d, dovetailBounded yesAt noAt (n + d) = some r := by
          intro d
          induction d with
          | zero => exact hprev
          | succ d' ih =>
            show dovetailBounded yesAt noAt ((n + d') + 1) = some r
            simp [dovetailBounded, ih]
        have heq : B + 1 = n + (B + 1 - n) := by have := hsound.1; omega
        rw [heq, hpers (B + 1 - n)] at hres
        injection hres with hr
        have : r.2 = n := congrArg Prod.snd hr
        omega
    exact dovetailBounded_none yesAt noAt n hnone_n
  cases b with
  | true =>
    exact Or.inl ⟨n, hsound.2, hYesSound n hsound.2, hmin⟩
  | false =>
    exact Or.inr ⟨n, hsound.2, hNoSound n hsound.2, hmin⟩


/-! ==========================================================================
    Part 2: Abstract Abelian Groups & Minkowski-Sum Brauer--Manin Emptiness
    ========================================================================== -/

/-- Self-contained abelian group structure (zero external imports). -/
structure AbGroup where
  G : Type
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

namespace AbGroup

/-- Scalar multiplication by a natural number `n • a`. -/
def nsmul (A : AbGroup) : Nat → A.G → A.G
  | 0, _ => A.zero
  | n + 1, a => A.add (nsmul A n a) a

theorem nsmul_zero (A : AbGroup) (n : Nat) : A.nsmul n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [nsmul, ih, A.add_zero]

theorem nsmul_add (A : AbGroup) (n : Nat) (a b : A.G) :
    A.nsmul n (A.add a b) = A.add (A.nsmul n a) (A.nsmul n b) := by
  induction n with
  | zero =>
    simp [nsmul, A.zero_add]
  | succ k ih =>
    simp only [nsmul, ih]
    rw [A.add_assoc, ← A.add_assoc (A.nsmul k b) a b, A.add_comm (A.nsmul k b) a,
        A.add_assoc, A.add_assoc]

theorem nsmul_add_nat (A : AbGroup) (m n : Nat) (a : A.G) :
    A.nsmul (m + n) a = A.add (A.nsmul m a) (A.nsmul n a) := by
  induction n with
  | zero => simp [nsmul, A.add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [nsmul, ih, A.add_assoc]

theorem nsmul_mul (A : AbGroup) (m n : Nat) (a : A.G) :
    A.nsmul (m * n) a = A.nsmul m (A.nsmul n a) := by
  induction m with
  | zero => simp [nsmul]
  | succ k ih =>
    rw [Nat.succ_mul, nsmul_add_nat, ih]
    rfl

theorem add_right_neg (A : AbGroup) (a : A.G) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem add_left_cancel (A : AbGroup) {a b c : A.G} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

/-- Product of two abelian groups (models finite tuples of Brauer classes). -/
def prod (A B : AbGroup) : AbGroup where
  G := A.G × B.G
  zero := (A.zero, B.zero)
  add p q := (A.add p.1 q.1, B.add p.2 q.2)
  neg p := (A.neg p.1, B.neg p.2)
  add_assoc p q r := Prod.ext (A.add_assoc p.1 q.1 r.1) (B.add_assoc p.2 q.2 r.2)
  zero_add p := Prod.ext (A.zero_add p.1) (B.zero_add p.2)
  add_zero p := Prod.ext (A.add_zero p.1) (B.add_zero p.2)
  add_left_neg p := Prod.ext (A.add_left_neg p.1) (B.add_left_neg p.2)
  add_comm p q := Prod.ext (A.add_comm p.1 q.1) (B.add_comm p.2 q.2)

/-- Homomorphism of abelian groups. -/
structure Hom (A B : AbGroup) where
  fn : A.G → B.G
  map_add : ∀ x y, fn (A.add x y) = B.add (fn x) (fn y)

theorem Hom.map_zero {A B : AbGroup} (f : Hom A B) : f.fn A.zero = B.zero := by
  have h : B.add (f.fn A.zero) (f.fn A.zero) = B.add (f.fn A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, B.add_zero]
  exact B.add_left_cancel h

theorem Hom.map_neg {A B : AbGroup} (f : Hom A B) (x : A.G) : f.fn (A.neg x) = B.neg (f.fn x) := by
  have h : B.add (f.fn x) (f.fn (A.neg x)) = B.add (f.fn x) (B.neg (f.fn x)) := by
    rw [← f.map_add, A.add_right_neg, f.map_zero, B.add_right_neg]
  exact B.add_left_cancel h

theorem Hom.map_nsmul {A B : AbGroup} (f : Hom A B) (n : Nat) (x : A.G) :
    f.fn (A.nsmul n x) = B.nsmul n (f.fn x) := by
  induction n with
  | zero => exact f.map_zero
  | succ k ih =>
    simp only [nsmul, f.map_add, ih]

end AbGroup

/-- Finite sum of an `AbGroup`-valued function over a list of places. -/
def finSum {Place : Type} (A : AbGroup) : List Place → (Place → A.G) → A.G
  | [], _ => A.zero
  | v :: vs, f => A.add (f v) (finSum A vs f)

/-- Inductive definition of membership in the Minkowski sum `∑_{v ∈ S} I_v ⊆ A.G`. -/
def minkowskiMem {Place : Type} (A : AbGroup) :
    List Place → (Place → A.G → Prop) → A.G → Prop
  | [], _, x => x = A.zero
  | v :: vs, I, x => ∃ a b, I v a ∧ minkowskiMem A vs I b ∧ x = A.add a b

/-- Every adelic tuple whose components at `v ∈ S` lie in `I v` has its finite sum
    in the Minkowski sum `∑_{v ∈ S} I_v`. -/
theorem finSum_mem_minkowski {Place : Type} (A : AbGroup)
    (I : Place → A.G → Prop) :
    ∀ (S : List Place) (f : Place → A.G),
      (∀ v, v ∈ S → I v (f v)) →
      minkowskiMem A S I (finSum A S f) := by
  intro S
  induction S with
  | nil =>
    intro f _
    rfl
  | cons v vs ih =>
    intro f hf
    refine ⟨f v, finSum A vs f, hf v (List.mem_cons_self ..), ?_, rfl⟩
    exact ih f (fun w hw => hf w (List.mem_cons_of_mem v hw))

/-- Converse (for duplicate-free place lists `S`): every element of the Minkowski sum
    `∑_{v ∈ S} I_v` is realized as `finSum A S f` for some choice `f` with `∀ v ∈ S, I v (f v)`. -/
theorem minkowski_iff_exists_tuple {Place : Type} [DecidableEq Place] (A : AbGroup)
    (I : Place → A.G → Prop) :
    ∀ (S : List Place), S.Nodup →
      ∀ x, minkowskiMem A S I x ↔
        ∃ f : Place → A.G, (∀ v, v ∈ S → I v (f v)) ∧ finSum A S f = x := by
  intro S
  induction S with
  | nil =>
    intro _ x
    constructor
    · intro hx
      refine ⟨fun _ => A.zero, fun _ h => False.elim (List.not_mem_nil h), hx.symm⟩
    · rintro ⟨_, _, hsum⟩
      exact hsum.symm
  | cons v vs ih =>
    intro hnodup x
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hv_notin, hvs_nodup⟩
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      rcases (ih hvs_nodup b).mp hb with ⟨f, hf, hsum⟩
      let g : Place → A.G := fun w => if w = v then a else f w
      have hfin_eq : finSum A vs g = finSum A vs f := by
        have haux : ∀ (L : List Place), v ∉ L → finSum A L g = finSum A L f := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons u us ihL =>
            intro hnotin
            have huv : u ≠ v := fun h => hnotin (h ▸ List.mem_cons_self ..)
            have hnotin' : v ∉ us := fun h => hnotin (List.mem_cons_of_mem u h)
            simp only [finSum, g, huv, ↓reduceIte, ihL hnotin']
        exact haux vs hv_notin
      refine ⟨g, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp [g, ha]
        · have hwv : w ≠ v := fun h => hv_notin (h ▸ hw')
          simp [g, hwv, hf w hw']
      · simp only [finSum, g, ↓reduceIte, hfin_eq, hsum]
    · rintro ⟨f, hf, rfl⟩
      exact finSum_mem_minkowski A I (v :: vs) f hf

/-- **Brauer--Manin Minkowski-Sum Emptiness Theorem:**
    If `0 ∉ ∑_{v ∈ S} I_v` in `A` (which may be a single `(1/d)Z/Z` or a finite product
    `∏_j (1/d_j)Z/Z` for a finite tuple of Azumaya algebras), then there is NO adelic point
    whose Brauer evaluation sum vanishes. -/
theorem bm_emptiness_of_zero_not_mem
    {Place : Type} {LocalPt : Place → Type} (A : AbGroup)
    (S : List Place)
    (ev : ∀ v, LocalPt v → A.G)
    (I : Place → A.G → Prop)
    (hI : ∀ v, v ∈ S → ∀ x : LocalPt v, I v (ev v x))
    (hObstr : ¬ minkowskiMem A S I A.zero) :
    ¬ ∃ (t : ∀ v, LocalPt v), finSum A S (fun v => ev v (t v)) = A.zero := by
  rintro ⟨t, hsum⟩
  have hmem := finSum_mem_minkowski A I S (fun v => ev v (t v)) (fun v hv => hI v hv (t v))
  rw [hsum] at hmem
  exact hObstr hmem

/-- **Global Non-Existence Certificate:**
    Combining Brauer--Manin reciprocity for global points with `0 ∉ ∑_{v ∈ S} I_v`
    certifies `X(k) = ∅`. -/
theorem bm_no_global_point
    {Place GlobalPt : Type} {LocalPt : Place → Type} (A : AbGroup)
    (S : List Place)
    (loc : ∀ v, GlobalPt → LocalPt v)
    (ev : ∀ v, LocalPt v → A.G)
    (I : Place → A.G → Prop)
    (hI : ∀ v, v ∈ S → ∀ x : LocalPt v, I v (ev v x))
    (hRecip : ∀ P : GlobalPt, finSum A S (fun v => ev v (loc v P)) = A.zero)
    (hObstr : ¬ minkowskiMem A S I A.zero) :
    GlobalPt → False := by
  intro P
  exact bm_emptiness_of_zero_not_mem A S ev I hI hObstr ⟨fun v => loc v P, hRecip P⟩


/-! ==========================================================================
    Part 3: [Sha26, Cor. 30.1] Stabilization & Exact Sha[ell^infty] Extraction
    ========================================================================== -/

/-- Abstract Kummer descent tower at a prime (or integer) `ell ≥ 2` over a group `G`
    modeling `Sha(A/k)[ell^infty]`.
    For each level `j ≥ 1`, we have a short exact sequence
      `0 -> M j --(iota j)--> S j --(pi j)--> G[ell^j] -> 0`
    and compatible transition maps `phi j2 j1 : S j2 -> S j1` (for `j1 ≤ j2`)
    inducing surjections `M j2 ->> M j1` and multiplication by `ell^{j2 - j1}` on `G`. -/
structure KummerTower (ell : Nat) where
  G : AbGroup
  M : Nat → AbGroup
  S : Nat → AbGroup
  iota : ∀ j, AbGroup.Hom (M j) (S j)
  pi : ∀ j, AbGroup.Hom (S j) G
  -- Exactness at level j: ker(pi j) = im(iota j) and im(pi j) = G[ell^j]
  exact_ker : ∀ j (s : (S j).G), (pi j).fn s = G.zero ↔ ∃ m, (iota j).fn m = s
  exact_im : ∀ j (g : G.G), (∃ s, (pi j).fn s = g) ↔ G.nsmul (ell ^ j) g = G.zero
  -- Compatible transition maps phi_{j+h, j} : S(j+h) -> S(j)
  phi : ∀ j h, AbGroup.Hom (S (j + h)) (S j)
  -- Compatibility with pi: pi_j(phi_{j+h, j}(s)) = ell^h • pi_{j+h}(s)
  phi_pi : ∀ j h (s : (S (j + h)).G),
    (pi j).fn ((phi j h).fn s) = G.nsmul (ell ^ h) ((pi (j + h)).fn s)
  -- Surjectivity on the Kummer subgroup M: every iota_j(m) lifts to iota_{j+h}(m')
  phi_M_surj : ∀ j h (m : (M j).G),
    ∃ m' : (M (j + h)).G, (phi j h).fn ((iota (j + h)).fn m') = (iota j).fn m

namespace KummerTower

variable {ell : Nat} (T : KummerTower ell)

/-- The image of `phi_{j+h, j} : S(j+h) -> S(j)`. -/
def imgPhi (j h : Nat) (s : (T.S j).G) : Prop :=
  ∃ s' : (T.S (j + h)).G, (T.phi j h).fn s' = s

/-- The Kummer subgroup `im(iota_j : M_j -> S_j)`. -/
def kummerImg (j : Nat) (s : (T.S j).G) : Prop :=
  ∃ m : (T.M j).G, (T.iota j).fn m = s

/-- **Theorem (`[Sha26, Cor. 30.1]`, First Part):**
    `im(S_{ell^{j+h}} -> S_{ell^j})` is the FULL preimage under `pi_j` of `(ell^h G)[ell^j]`. -/
theorem cor30_1_image_preimage (j h : Nat) (s : (T.S j).G) :
    T.imgPhi j h s ↔
      ∃ g : T.G.G, T.G.nsmul (ell ^ (j + h)) g = T.G.zero ∧
        (T.pi j).fn s = T.G.nsmul (ell ^ h) g := by
  constructor
  · rintro ⟨s', rfl⟩
    refine ⟨(T.pi (j + h)).fn s', ?_, T.phi_pi j h s'⟩
    exact (T.exact_im (j + h) ((T.pi (j + h)).fn s')).mp ⟨s', rfl⟩
  · rintro ⟨g, hg_tors, hpi_s⟩
    rcases (T.exact_im (j + h) g).mpr hg_tors with ⟨s1, hs1⟩
    -- Difference s - phi(s1) lies in ker(pi_j) = im(iota_j)
    let diff := (T.S j).add s ((T.S j).neg ((T.phi j h).fn s1))
    have hdiff_ker : (T.pi j).fn diff = T.G.zero := by
      simp only [diff]
      rw [(T.pi j).map_add, (T.pi j).map_neg, T.phi_pi j h s1, hs1, hpi_s, T.G.add_right_neg]
    rcases (T.exact_ker j diff).mp hdiff_ker with ⟨m, hm⟩
    rcases T.phi_M_surj j h m with ⟨m', hm'⟩
    refine ⟨(T.S (j + h)).add s1 ((T.iota (j + h)).fn m'), ?_⟩
    rw [(T.phi j h).map_add, hm', hm]
    simp only [diff]
    rw [(T.S j).add_comm s _, ← (T.S j).add_assoc, (T.S j).add_right_neg, (T.S j).zero_add]

/-- Every Kummer image element lies in `im(S_{ell^{j+h}} -> S_{ell^j})`. -/
theorem kummerImg_sub_imgPhi (j h : Nat) (s : (T.S j).G) (hs : T.kummerImg j s) :
    T.imgPhi j h s := by
  rcases hs with ⟨m, rfl⟩
  rcases T.phi_M_surj j h m with ⟨m', hm'⟩
  exact ⟨(T.iota (j + h)).fn m', hm'⟩

/-- Helper: if `G` is `ell`-primary (every element is killed by some power of `ell`)
    and `ell^k • g ≠ 0`, then some multiple of `g` has order dividing `ell^{k+1}`
    while still not killed by `ell^k`. -/
theorem exists_order_ell_succ
    (hPrimary : ∀ g : T.G.G, ∃ e, T.G.nsmul (ell ^ e) g = T.G.zero)
    (k : Nat) (g : T.G.G) (hne : T.G.nsmul (ell ^ k) g ≠ T.G.zero) :
    ∃ g' : T.G.G, T.G.nsmul (ell ^ (k + 1)) g' = T.G.zero ∧ T.G.nsmul (ell ^ k) g' ≠ T.G.zero := by
  -- Induct on the least exponent `e` killing `g`.
  rcases hPrimary g with ⟨e, he⟩
  have hge : k + 1 ≤ e := by
    apply Classical.byContradiction
    intro hlt
    have hle : e ≤ k := by omega
    have hkill : T.G.nsmul (ell ^ k) g = T.G.zero := by
      have hk : ell ^ k = ell ^ (k - e) * ell ^ e := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hk, T.G.nsmul_mul, he, T.G.nsmul_zero]
    exact hne hkill
  -- Induction on `d = e - (k + 1)`
  have hstep : ∀ d (x : T.G.G),
      T.G.nsmul (ell ^ (k + 1 + d)) x = T.G.zero →
      T.G.nsmul (ell ^ k) x ≠ T.G.zero →
      ∃ g' : T.G.G, T.G.nsmul (ell ^ (k + 1)) g' = T.G.zero ∧
                    T.G.nsmul (ell ^ k) g' ≠ T.G.zero := by
    intro d
    induction d with
    | zero =>
      intro x hx1 hx2
      exact ⟨x, hx1, hx2⟩
    | succ d' ih =>
      intro x hx1 hx2
      by_cases hmid : T.G.nsmul (ell ^ (k + 1 + d')) x = T.G.zero
      · exact ih x hmid hx2
      · -- Multiply x by ell^{d' + 1}: wait, just multiply by ell!
        let y := T.G.nsmul ell x
        have hy1 : T.G.nsmul (ell ^ (k + 1 + d')) y = T.G.zero := by
          simp only [y]
          rw [← T.G.nsmul_mul]
          have hexp : ell ^ (k + 1 + d') * ell = ell ^ (k + 1 + (d' + 1)) := by
            rw [← Nat.pow_succ]
            rfl
          rw [hexp]
          exact hx1
        by_cases hy2 : T.G.nsmul (ell ^ k) y = T.G.zero
        · -- Actually `ell^k • (ell • x) = ell^{k+1} • x = 0`, contradicting hmid if d'=0;
          -- if d' > 0, `ell^{k+1} • x = 0` already gives x itself!
          have hx_k1 : T.G.nsmul (ell ^ (k + 1)) x = T.G.zero := by
            simp only [y] at hy2
            rw [← T.G.nsmul_mul, ← Nat.pow_succ] at hy2
            exact hy2
          exact ⟨x, hx_k1, hx2⟩
        · exact ih y hy1 hy2
  have heq : e = k + 1 + (e - (k + 1)) := by omega
  rw [heq] at he
  exact hstep (e - (k + 1)) g he hne

/-- **Theorem (`[Sha26, Cor. 30.1]`, Stabilization Criterion at Level 1):**
    For an `ell`-primary group `G`, `U_k = im(S_{ell^{k+1}} -> S_ell)` equals the Kummer
    image `im(M_1 -> S_1)` IF AND ONLY IF `ell^k` annihilates all of `G`. -/
theorem cor30_1_stabilization_iff
    (hPrimary : ∀ g : T.G.G, ∃ e, T.G.nsmul (ell ^ e) g = T.G.zero) (k : Nat) :
    (∀ s : (T.S 1).G, T.imgPhi 1 k s ↔ T.kummerImg 1 s) ↔
      (∀ g : T.G.G, T.G.nsmul (ell ^ k) g = T.G.zero) := by
  constructor
  · intro hEq g
    apply Classical.byContradiction
    intro hne
    rcases T.exists_order_ell_succ hPrimary k g hne with ⟨g', hg'1, hg'ne⟩
    -- Notice ell^k • g' is killed by ell^1, so it lifts to s in S_1!
    have hkill1 : T.G.nsmul (ell ^ 1) (T.G.nsmul (ell ^ k) g') = T.G.zero := by
      rw [← T.G.nsmul_mul, Nat.pow_one, Nat.mul_comm, ← Nat.pow_succ]
      exact hg'1
    rcases (T.exact_im 1 (T.G.nsmul (ell ^ k) g')).mpr hkill1 with ⟨s, hs⟩
    have himg : T.imgPhi 1 k s := by
      rw [T.cor30_1_image_preimage 1 k s]
      refine ⟨g', ?_, hs⟩
      have hexp : 1 + k = k + 1 := Nat.add_comm 1 k
      rw [hexp]
      exact hg'1
    have hkum : T.kummerImg 1 s := (hEq s).mp himg
    have hzero : (T.pi 1).fn s = T.G.zero := (T.exact_ker 1 s).mpr hkum
    rw [hs] at hzero
    exact hg'ne hzero
  · intro hAnn s
    constructor
    · intro himg
      rw [T.cor30_1_image_preimage 1 k s] at himg
      rcases himg with ⟨g, _, hpi⟩
      rw [hAnn g] at hpi
      exact (T.exact_ker 1 s).mp hpi
    · exact T.kummerImg_sub_imgPhi 1 k s

/-- **Two-Sided Stopping Theorem:**
    If `L_t ⊆ K` (sound lower bound from enumerated rational points), then
    `L_t = U_k` holds IF AND ONLY IF both `L_t = K` (points generate `A(k)/ell A(k)`)
    AND `ell^k` annihilates all of `Sha(A/k)[ell^infty]`. -/
theorem cor30_1_two_sided_stopping
    (hPrimary : ∀ g : T.G.G, ∃ e, T.G.nsmul (ell ^ e) g = T.G.zero)
    (L : (T.S 1).G → Prop)
    (hL_sub_K : ∀ s, L s → T.kummerImg 1 s) (k : Nat) :
    (∀ s, L s ↔ T.imgPhi 1 k s) ↔
      ((∀ s, L s ↔ T.kummerImg 1 s) ∧ (∀ g : T.G.G, T.G.nsmul (ell ^ k) g = T.G.zero)) := by
  constructor
  · intro hLU
    have hUK : ∀ s, T.imgPhi 1 k s ↔ T.kummerImg 1 s := by
      intro s
      constructor
      · intro hU; exact hL_sub_K s ((hLU s).mpr hU)
      · exact T.kummerImg_sub_imgPhi 1 k s
    have hAnn := (T.cor30_1_stabilization_iff hPrimary k).mp hUK
    have hLK : ∀ s, L s ↔ T.kummerImg 1 s := fun s => (hLU s).trans (hUK s)
    exact ⟨hLK, hAnn⟩
  · rintro ⟨hLK, hAnn⟩ s
    have hUK := (T.cor30_1_stabilization_iff hPrimary k).mpr hAnn s
    exact (hLK s).trans hUK.symm

/-- **Termination Theorem:**
    Whenever `Sha(A/k)[ell^infty]` has finite exponent `ell^{k0}` and point enumeration
    eventually generates `A(k)/ell A(k)` at step `t0`, the two-sided search terminates
    with `L_{t0} = U_{k0}`. -/
theorem cor30_1_termination
    (hPrimary : ∀ g : T.G.G, ∃ e, T.G.nsmul (ell ^ e) g = T.G.zero)
    (L : Nat → (T.S 1).G → Prop)
    (hL_sub : ∀ t s, L t s → T.kummerImg 1 s)
    (hL_fin : ∃ t0, ∀ s, T.kummerImg 1 s → L t0 s)
    (hG_fin : ∃ k0, ∀ g : T.G.G, T.G.nsmul (ell ^ k0) g = T.G.zero) :
    ∃ t k, ∀ s, L t s ↔ T.imgPhi 1 k s := by
  rcases hL_fin with ⟨t0, ht0⟩
  rcases hG_fin with ⟨k0, hk0⟩
  refine ⟨t0, k0, ?_⟩
  exact (T.cor30_1_two_sided_stopping hPrimary (L t0) (hL_sub t0) k0).mpr
    ⟨fun s => ⟨hL_sub t0 s, ht0 s⟩, hk0⟩

/-- **Exact `Sha(A/k)[ell^infty]` Extraction Theorem:**
    At any `k` where `ell^k` annihilates all of `G`, the homomorphism `pi_k : S_k -> G`
    is SURJECTIVE onto all of `G` and its kernel is PRECISELY `im(S_{2k} -> S_k)`.
    By the First Isomorphism Theorem, `S_k / im(S_{2k} -> S_k) ≅ G = Sha(A/k)[ell^infty]`. -/
theorem exact_sha_extraction (k : Nat)
    (hAnn : ∀ g : T.G.G, T.G.nsmul (ell ^ k) g = T.G.zero) :
    (∀ g : T.G.G, ∃ s : (T.S k).G, (T.pi k).fn s = g) ∧
    (∀ s : (T.S k).G, (T.pi k).fn s = T.G.zero ↔ T.imgPhi k k s) := by
  constructor
  · intro g
    exact (T.exact_im k g).mpr (hAnn g)
  · intro s
    constructor
    · intro hzero
      have hkum : T.kummerImg k s := (T.exact_ker k s).mp hzero
      exact T.kummerImg_sub_imgPhi k k s hkum
    · intro himg
      rw [T.cor30_1_image_preimage k k s] at himg
      rcases himg with ⟨g, _, hpi⟩
      rw [hpi, hAnn g]

end KummerTower


/-! ==========================================================================
    Part 4: Exact Rational Interval Uniqueness & Full Sha Assembly / Boundary
    ========================================================================== -/

/-- **Interval Uniqueness Lemma:**
    If an interval `[lo / den, hi / den]` of width strictly less than `1/2`
    (expressed without division as `2 * (hi - lo) < den`, with `den > 0`)
    contains two integers `N1` and `N2`, then `N1 = N2`. -/
theorem rational_interval_unique_int (lo hi : Int) (den : Nat) (hden : den > 0)
    (hwidth : 2 * (hi - lo) < (den : Int))
    (N1 N2 : Int)
    (h1 : lo ≤ N1 * (den : Int) ∧ N1 * (den : Int) ≤ hi)
    (h2 : lo ≤ N2 * (den : Int) ∧ N2 * (den : Int) ≤ hi) :
    N1 = N2 := by
  have hd : (den : Int) > 0 := by omega
  have hdiff1 : (N1 - N2) * (den : Int) ≤ hi - lo := by
    have : N1 * (den : Int) - N2 * (den : Int) ≤ hi - lo := by omega
    rw [Int.sub_mul]
    exact this
  have hdiff2 : (N2 - N1) * (den : Int) ≤ hi - lo := by
    have : N2 * (den : Int) - N1 * (den : Int) ≤ hi - lo := by omega
    rw [Int.sub_mul]
    exact this
  have h1' : 2 * ((N1 - N2) * (den : Int)) < (den : Int) := by omega
  have h2' : 2 * ((N2 - N1) * (den : Int)) < (den : Int) := by omega
  apply Classical.byContradiction
  intro hne
  rcases Int.lt_or_gt_of_ne hne with hlt | hgt
  · have hge : N2 - N1 ≥ 1 := by omega
    have hmul : (N2 - N1) * (den : Int) ≥ 1 * (den : Int) :=
      Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hd)
    omega
  · have hge : N1 - N2 ≥ 1 := by omega
    have hmul : (N1 - N2) * (den : Int) ≥ 1 * (den : Int) :=
      Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hd)
    omega

/-- **Exact Finite-Abelian-Group Assembly (Rank ≤ 1 Order-Matching Theorem):**
    Given a finite abelian group whose order is `N > 0` and whose `ell`-primary component
    orders `ordP ell` satisfy `ordP ell ∣ N` and `ordP ell = 1` whenever `¬ (ell ∣ N)`
    (because every prime dividing `#Sha[ell^infty]` must divide `#Sha = N`),
    any two prime-primary decompositions agreeing on all `ell ∣ N` agree at EVERY prime `ell`. -/
theorem primary_assembly_from_order (N : Nat) (ord1 ord2 : Nat → Nat)
    (hTriv1 : ∀ ell, ¬ (ell ∣ N) → ord1 ell = 1)
    (hTriv2 : ∀ ell, ¬ (ell ∣ N) → ord2 ell = 1)
    (hAgree : ∀ ell, ell ∣ N → ord1 ell = ord2 ell) :
    ∀ ell, ord1 ell = ord2 ell := by
  intro ell
  by_cases hdiv : ell ∣ N
  · exact hAgree ell hdiv
  · rw [hTriv1 ell hdiv, hTriv2 ell hdiv]

/-- **Rank ≥ 2 Computability Boundary Equivalence (Proposition 1.7 Backbone):**
    For a predicate `nontrivial : Nat → Prop` (modeling `Sha(A/k)[ell] ≠ 0`),
    an upper bound `B` on all nontrivial primes restricts the support to `{ell | ell ≤ B}`;
    conversely, any finite list `L` enumerating the support yields an explicit upper bound `B`. -/
def listMax : List Nat → Nat
  | [] => 1
  | x :: xs => Nat.max x (listMax xs)

theorem le_listMax_of_mem : ∀ (L : List Nat) (x : Nat), x ∈ L → x ≤ listMax L := by
  intro L
  induction L with
  | nil => intro x h; exact False.elim (List.not_mem_nil h)
  | cons y ys ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_max_left x (listMax ys)
    · exact Nat.le_trans (ih x h') (Nat.le_max_right y (listMax ys))

theorem support_bound_equiv (nontrivial : Nat → Prop) :
    (∃ B : Nat, ∀ ell, nontrivial ell → ell ≤ B) ↔
    (∃ L : List Nat, ∀ ell, nontrivial ell → ell ∈ L) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨List.range (B + 1), fun ell h => ?_⟩
    exact List.mem_range.mpr (Nat.lt_succ_of_le (hB ell h))
  · rintro ⟨L, hL⟩
    exact ⟨listMax L, fun ell h => le_listMax_of_mem L ell (hL ell h)⟩


/-! ==========================================================================
    Part 5: Infinite-Descent Height-Bound Termination Lemma for A(k)
    ========================================================================== -/

/-- Subgroup of an abelian group `A` inductively generated by a predicate `S : A.G → Prop`. -/
inductive SubgroupGen (A : AbGroup) (S : A.G → Prop) : A.G → Prop
  | of_mem : ∀ x, S x → SubgroupGen A S x
  | zero : SubgroupGen A S A.zero
  | add : ∀ x y, SubgroupGen A S x → SubgroupGen A S y → SubgroupGen A S (A.add x y)
  | neg : ∀ x, SubgroupGen A S x → SubgroupGen A S (A.neg x)

/-- **Parallelogram Strict Descent Inequality (Exact Scaled Form):**
    If `4 * y ≤ 2 * x + 2 * M0` and `M0 < x`, then `y < x` strictly. -/
theorem parallelogram_strict_descent (x y M0 : Int)
    (hpar : 4 * y ≤ 2 * x + 2 * M0) (hgt : M0 < x) : y < x := by
  omega

/-- **Naive-vs-Canonical Height Bound Transfer (Exact Scaled Form):**
    If `|hhat(P) - h(P)| ≤ C/3` (written `3 * hhat P ≤ 3 * h P + C` and
    `3 * h P ≤ 3 * hhat P + C`) and `M1 = max_h + C/3` (written `3 * M0 ≤ 3 * max_h + C`),
    then every `Q` with `hhat Q ≤ M0` satisfies `3 * h Q ≤ 3 * max_h + 2 * C`. -/
theorem naive_height_bound_transfer (hQ hhatQ M0 max_h C : Int)
    (hcomp : 3 * hQ ≤ 3 * hhatQ + C)
    (hM0 : 3 * M0 ≤ 3 * max_h + C)
    (hle : hhatQ ≤ M0) :
    3 * hQ ≤ 3 * max_h + 2 * C := by
  omega

/-- **Infinite-Descent Generation Theorem for `A(k)`:**
    Let `A` be an abelian group equipped with a canonical height `hhat : A.G → H`
    into an ordered value type `(H, le, lt)` satisfying Northcott well-foundedness
    `WellFounded (fun P Q => lt (hhat P) (hhat Q))`.
    Suppose `R : List A.G` is a complete set of coset representatives for `A / 2A`,
    every `r ∈ R` satisfies `le (hhat r) M0`, and the parallelogram law gives strict
    descent `lt (hhat P') (hhat P)` whenever `P = r + 2P'` with `¬ le (hhat P) M0`.
    Then the bounded-height subset `{Q : A.G | le (hhat Q) M0}` generates ALL of `A`. -/
theorem infinite_descent_generates
    {H : Type} (le lt : H → H → Prop)
    (A : AbGroup) (hhat : A.G → H) (M0 : H)
    (R : List A.G)
    (hNorthcott : WellFounded (fun P Q : A.G => lt (hhat P) (hhat Q)))
    (hCosets : ∀ P : A.G, ∃ r, r ∈ R ∧ ∃ P' : A.G, P = A.add r (A.add P' P'))
    (hR_bound : ∀ r, r ∈ R → le (hhat r) M0)
    (hDescent : ∀ P r P', r ∈ R → P = A.add r (A.add P' P') →
                          ¬ le (hhat P) M0 → lt (hhat P') (hhat P)) :
    ∀ P : A.G, SubgroupGen A (fun Q => le (hhat Q) M0) P := by
  intro P
  refine hNorthcott.induction P ?_
  intro x ih
  by_cases hx : le (hhat x) M0
  · exact SubgroupGen.of_mem x hx
  · rcases hCosets x with ⟨r, hr, x', heq⟩
    have hlt : lt (hhat x') (hhat x) := hDescent x r x' hr heq hx
    have hx'_gen : SubgroupGen A (fun Q => le (hhat Q) M0) x' := ih x' hlt
    have hr_gen : SubgroupGen A (fun Q => le (hhat Q) M0) r :=
      SubgroupGen.of_mem r (hR_bound r hr)
    rw [heq]
    exact SubgroupGen.add r (A.add x' x') hr_gen (SubgroupGen.add x' x' hx'_gen hx'_gen)

end ShaDecidability

/-! ==========================================================================
    Axiom Audit (Every main theorem must depend ONLY on standard Lean axioms)
    ========================================================================== -/

#print axioms ShaDecidability.dovetailBounded_sound
#print axioms ShaDecidability.dovetailBounded_complete
#print axioms ShaDecidability.two_sided_dovetailing
#print axioms ShaDecidability.minkowski_iff_exists_tuple
#print axioms ShaDecidability.bm_emptiness_of_zero_not_mem
#print axioms ShaDecidability.bm_no_global_point
#print axioms ShaDecidability.KummerTower.cor30_1_image_preimage
#print axioms ShaDecidability.KummerTower.cor30_1_stabilization_iff
#print axioms ShaDecidability.KummerTower.cor30_1_two_sided_stopping
#print axioms ShaDecidability.KummerTower.cor30_1_termination
#print axioms ShaDecidability.KummerTower.exact_sha_extraction
#print axioms ShaDecidability.rational_interval_unique_int
#print axioms ShaDecidability.primary_assembly_from_order
#print axioms ShaDecidability.support_bound_equiv
#print axioms ShaDecidability.parallelogram_strict_descent
#print axioms ShaDecidability.naive_height_bound_transfer
#print axioms ShaDecidability.infinite_descent_generates
