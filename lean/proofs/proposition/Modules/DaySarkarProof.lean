import Mathlib

/- Day and Sarkar, On a Conjecture of Nagy on Extremal Densities, Conjecture 1.
   The proof uses finite weighted hosts, nonnegative mixtures of pattern
   counts, two endpoint inequalities, and a finite compression argument
   following Blekherman and Patel (arXiv:2002.12117, Section 3).
   The block below adapts the indicated Apache-2.0 counting proof. -/

/- Copyright 2026 The Omega Institute
   Adapted from the-omega-institute/trureturing at 805cb53efdb89830c4c8da05fb24ea4c6c5f0551.
   D5/S3/Combinatorics/ExtremalDensity/ThreeClassHomomorphismLimit.lean
   Apache-2.0. See the repository LICENSE. The convergence lemma is public here.
   Changed the dependencies, namespace and visibility for this proof. -/
noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace DaySarkar.ThreeClass
open scoped Classical

def yW (beta q : ℝ) : ℝ := Real.sqrt beta * q
def rW (beta q : ℝ) : ℝ := 1 - Real.sqrt (1 - beta * (1 - q ^ 2))
def bW (beta q : ℝ) : ℝ :=
  Real.sqrt (1 - beta * (1 - q ^ 2)) - Real.sqrt beta * q

def vertexClass (beta q : ℝ) (n : ℕ) (i : Fin n) : Fin 3 :=
  if i.val < ⌊yW beta q * n⌋₊ then 1
  else if i.val < ⌊yW beta q * n⌋₊ + ⌊rW beta q * n⌋₊ then 0 else 2

def classAllowed (a b : Fin 3) : Prop :=
  (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 0) ∨ a = 0 ∨ b = 0

def tGraph (beta q : ℝ) (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ classAllowed (vertexClass beta q n i) (vertexClass beta q n j)
  symm := ⟨by
    intro i j h
    rcases h with ⟨hne,h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

def homCount {v n : ℕ} (G : SimpleGraph (Fin v)) (H : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {f : Fin v → Fin n // ∀ i j, G.Adj i j → H.Adj (f i) (f j)}

def tDens {v : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ => (homCount G (tGraph beta q n) : ℝ) / (n : ℝ)^v)

def colourWeight (beta q : ℝ) (a : Fin 3) : ℝ :=
  if a = 0 then rW beta q else if a = 1 then yW beta q else bW beta q

def independentWeight (a : Fin 3) : ℝ := (a.val : ℝ) / 2

def admissible {v : ℕ} (G : SimpleGraph (Fin v)) (c : Fin v → Fin 3) : Prop :=
  ∀ i j, G.Adj i j → independentWeight (c i) + independentWeight (c j) ≤ 1

def weightingSum {v : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ) : ℝ :=
  by
    classical
    exact ∑ c : Fin v → Fin 3, if admissible G c then ∏ i, colourWeight beta q (c i) else 0

private theorem classAllowed_iff (a b : Fin 3) :
    classAllowed a b ↔ independentWeight a + independentWeight b ≤ 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [classAllowed, independentWeight]

theorem weights_valid (beta q : ℝ) (hb : beta ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    0 ≤ yW beta q ∧ 0 ≤ rW beta q ∧ 0 ≤ bW beta q ∧
    yW beta q + rW beta q + bW beta q = 1 := by
  have hq2 : q^2 ≤ 1 := by nlinarith [hq.1,hq.2]
  have hd : 0 ≤ 1 - beta * (1-q^2) := by nlinarith [hb.2,sq_nonneg q]
  have hd1 : 1 - beta * (1-q^2) ≤ 1 := by nlinarith [hb.1]
  have hs := Real.sq_sqrt hb.1
  have hy : 0 ≤ yW beta q := mul_nonneg (Real.sqrt_nonneg _) hq.1
  refine ⟨hy, ?_, ?_, ?_⟩
  · dsimp [rW]
    have ht : Real.sqrt (1-beta*(1-q^2)) ≤ 1 := by
      exact (Real.sqrt_le_one).mpr hd1
    linarith
  · dsimp [bW]
    have h2 : (Real.sqrt beta * q)^2 ≤ 1-beta*(1-q^2) := by
      rw [mul_pow,hs]
      nlinarith [hb.2]
    exact sub_nonneg.mpr ((Real.le_sqrt (by exact hy) hd).mpr h2)
  · dsimp [yW,rW,bW]; ring

private theorem floor_ratio_limit (w : ℝ) (hw : 0 ≤ w) :
    Tendsto (fun n : ℕ => (⌊w*(n : ℝ)⌋₊ : ℝ)/(n : ℝ)) atTop (𝓝 w) := by
  exact (tendsto_nat_floor_mul_div_atTop hw).comp tendsto_natCast_atTop_atTop

private def classSize (beta q : ℝ) (n : ℕ) (a : Fin 3) : ℕ :=
  Nat.card {i : Fin n // vertexClass beta q n i = a}

private theorem classSum_bound (beta q : ℝ) (n : ℕ)
    (hb : beta ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ⌊yW beta q * n⌋₊ + ⌊rW beta q * n⌋₊ ≤ n := by
  obtain ⟨hy,hr,hb0,hs⟩ := weights_valid beta q hb hq
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hf := add_le_add (Nat.floor_le (mul_nonneg hy hn)) (Nat.floor_le (mul_nonneg hr hn))
  have ht : yW beta q * n + rW beta q * n ≤ (n : ℝ) := by nlinarith [mul_nonneg hb0 hn]
  exact_mod_cast (hf.trans ht)

private theorem classSize_yellow (beta q : ℝ) (n : ℕ)
    (hb : beta ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    classSize beta q n 1 = ⌊yW beta q * n⌋₊ := by
  classical
  let Y := ⌊yW beta q * n⌋₊
  have hYn : Y ≤ n := (Nat.le_add_right _ _).trans (classSum_bound beta q n hb hq)
  have hclass (i : Fin n) : vertexClass beta q n i = 1 ↔ i.val < Y := by
    dsimp [vertexClass, Y]
    split_ifs <;> norm_num [Fin.ext_iff] <;> omega
  rw [classSize, Nat.card_congr (Equiv.subtypeEquivRight hclass), Nat.card_eq_fintype_card]
  exact Fintype.card_fin_lt_of_le hYn

private theorem classSize_red (beta q : ℝ) (n : ℕ)
    (hb : beta ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    classSize beta q n 0 = ⌊rW beta q * n⌋₊ := by
  classical
  let Y := ⌊yW beta q * n⌋₊
  let R := ⌊rW beta q * n⌋₊
  have hYR : Y + R ≤ n := classSum_bound beta q n hb hq
  let A : Finset (Fin n) := univ.filter (fun i => i.val < Y + R)
  let B : Finset (Fin n) := univ.filter (fun i => i.val < Y)
  have hBA : B ⊆ A := by
    intro i hi
    simp only [A, B, mem_filter, mem_univ, true_and] at hi ⊢
    omega
  have hA : A.card = Y + R := by
    rw [show A = univ.filter (fun i => i.val < Y + R) from rfl,
      ← Fintype.card_subtype]
    exact Fintype.card_fin_lt_of_le hYR
  have hB : B.card = Y := by
    rw [show B = univ.filter (fun i => i.val < Y) from rfl,
      ← Fintype.card_subtype]
    exact Fintype.card_fin_lt_of_le (by omega)
  have hclass (i : Fin n) : vertexClass beta q n i = 0 ↔ i ∈ A \ B := by
    simp only [A, B, mem_sdiff, mem_filter, mem_univ, true_and]
    dsimp [vertexClass, Y, R]
    split_ifs <;> norm_num [Fin.ext_iff] <;> omega
  rw [classSize, Nat.card_congr (Equiv.subtypeEquivRight hclass), Nat.card_eq_fintype_card,
    Fintype.card_coe, card_sdiff_of_subset hBA, hA, hB]
  dsimp [Y, R]
  omega

private theorem classSize_blue (beta q : ℝ) (n : ℕ)
    (hb : beta ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    classSize beta q n 2 = n - (⌊yW beta q * n⌋₊ + ⌊rW beta q * n⌋₊) := by
  classical
  let Y := ⌊yW beta q * n⌋₊
  let R := ⌊rW beta q * n⌋₊
  have hYR : Y + R ≤ n := classSum_bound beta q n hb hq
  have hclass (i : Fin n) : vertexClass beta q n i = 2 ↔ ¬ i.val < Y + R := by
    dsimp [vertexClass, Y, R]
    split_ifs <;> norm_num [Fin.ext_iff] <;> omega
  rw [classSize, Nat.card_congr (Equiv.subtypeEquivRight hclass), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin_lt_of_le hYR]

private theorem classSize_ratio_limit (beta q : ℝ)
    (hb : beta ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (a : Fin 3) :
    Tendsto (fun n : ℕ => (classSize beta q n a : ℝ) / n) atTop
      (𝓝 (colourWeight beta q a)) := by
  obtain ⟨hy,hr,hb0,hs⟩ := weights_valid beta q hb hq
  have hY := floor_ratio_limit (yW beta q) hy
  have hR := floor_ratio_limit (rW beta q) hr
  fin_cases a
  · simpa [colourWeight,classSize_red beta q _ hb hq] using hR
  · simpa [colourWeight,classSize_yellow beta q _ hb hq] using hY
  · have hB := ((tendsto_const_nhds (x := (1 : ℝ))).sub hY).sub hR
    have hs' : 1-yW beta q-rW beta q = bW beta q := by linarith
    rw [hs'] at hB
    apply hB.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    change 1 - (⌊yW beta q * n⌋₊ : ℝ)/n - (⌊rW beta q * n⌋₊ : ℝ)/n = (classSize beta q n 2 : ℝ)/n
    rw [classSize_blue beta q n hb hq,Nat.cast_sub (classSum_bound beta q n hb hq),Nat.cast_add]
    field_simp [hn0]; ring

private theorem colourFibre_card {v n : ℕ} (cls : Fin n → Fin 3) (c : Fin v → Fin 3) :
    Nat.card ({f : Fin v → Fin n // ∀ i, cls (f i) = c i}) = ∏ i, Nat.card {a : Fin n // cls a = c i} := by
  classical
  exact (Nat.card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin v => Fin n)
    (p := fun i a => cls a = c i))).trans Nat.card_pi

private def idealCount {v n : ℕ} (G : SimpleGraph (Fin v)) (cls : Fin n → Fin 3) : ℕ :=
  Nat.card {f : Fin v → Fin n // admissible G (cls ∘ f)}

private theorem idealCount_split {v n : ℕ} (G : SimpleGraph (Fin v)) (cls : Fin n → Fin 3) :
    idealCount G cls = ∑ c : Fin v → Fin 3,
      if admissible G c then ∏ i, Nat.card {a : Fin n // cls a = c i} else 0 := by
  classical
  let e : {f : Fin v → Fin n // admissible G (cls ∘ f)} ≃
      (Σ c : {c : Fin v → Fin 3 // admissible G c}, {f : Fin v → Fin n // ∀ i, cls (f i) = c.val i}) :=
    { toFun := fun f => ⟨⟨cls ∘ f.val, f.property⟩,⟨f.val,fun i => rfl⟩⟩
      invFun := fun p => ⟨p.2.val, by
        have h : cls ∘ p.2.val = p.1.val := funext p.2.property
        rw [h]; exact p.1.property⟩
      left_inv := by intro f; rfl
      right_inv := by
        intro p
        rcases p with ⟨⟨c,hc⟩,⟨f,hf⟩⟩
        have heq : cls ∘ f = c := funext hf
        subst c
        rfl }
  rw [idealCount,Nat.card_congr e,Nat.card_sigma]
  simp_rw [colourFibre_card]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (p := admissible G) (Finset.univ.filter (admissible G)) (by intro x; simp) (fun c => ∏ i, Nat.card {a : Fin n // cls a = c i})).symm

private theorem collision_card_bound {v n : ℕ} (i j : Fin v) (hij : i ≠ j) :
    Nat.card {f : Fin v → Fin n // f i = f j} ≤ n^(v-1) := by
  classical
  let restrict : {f : Fin v → Fin n // f i = f j} → ({k : Fin v // k ≠ j} → Fin n) :=
    fun f k => f.val k.val
  have hr : Function.Injective restrict := by
    intro f g heq
    apply Subtype.ext
    funext k
    by_cases hk : k = j
    · subst k
      have hi : f.val i = g.val i := congrFun heq ⟨i,hij⟩
      exact f.property.symm.trans (hi.trans g.property)
    · exact congrFun heq ⟨k,hk⟩
  have hc : Nat.card {k : Fin v // k ≠ j} = v-1 := by
    rw [Nat.card_eq_fintype_card]
    simpa using (Fintype.card_subtype_compl (fun k : Fin v => k = j))
  calc
    _ ≤ Nat.card ({k : Fin v // k ≠ j} → Fin n) := Nat.card_le_card_of_injective restrict hr
    _ = n^(v-1) := by rw [Nat.card_fun,Nat.card_fin,hc]

private def homPredicate {v n : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ) (f : Fin v → Fin n) : Prop :=
  ∀ i j, G.Adj i j → (tGraph beta q n).Adj (f i) (f j)

private theorem hom_admissible {v n : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ)
    (f : Fin v → Fin n) (hf : homPredicate G beta q f) :
    admissible G (vertexClass beta q n ∘ f) := by
  intro i j hG
  exact (classAllowed_iff _ _).mp (hf i j hG).2

private def badPredicate {v n : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ) (f : Fin v → Fin n) : Prop :=
  admissible G (vertexClass beta q n ∘ f) ∧ ¬ homPredicate G beta q f

private theorem bad_collision {v n : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ)
    (f : Fin v → Fin n) (hf : badPredicate G beta q f) :
    ∃ i j, G.Adj i j ∧ f i = f j := by
  by_contra h
  push Not at h
  apply hf.2
  intro i j hG
  exact ⟨h i j hG,(classAllowed_iff _ _).mpr (hf.1 i j hG)⟩

private theorem bad_count_bound {v n : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ) :
    Nat.card {f : Fin v → Fin n // badPredicate G beta q f} ≤ v^2*n^(v-1) := by
  classical
  let Bad := {f : Fin v → Fin n // badPredicate G beta q f}
  choose I J hAdj hEq using (fun f : Bad => bad_collision G beta q f.val f.property)
  let encode : Bad → (Σ e : {p : Fin v × Fin v // G.Adj p.1 p.2},
      {f : Fin v → Fin n // f e.val.1 = f e.val.2}) :=
    fun f => ⟨⟨(I f,J f),hAdj f⟩,⟨f.val,hEq f⟩⟩
  have hinj : Function.Injective encode := by
    intro f g h
    apply Subtype.ext
    exact congrArg (fun p => p.2.val) h
  have hcard : Nat.card {p : Fin v × Fin v // G.Adj p.1 p.2} ≤ v^2 := by
    rw [Nat.card_eq_fintype_card]
    simpa [pow_two] using Fintype.card_subtype_le (fun p : Fin v × Fin v => G.Adj p.1 p.2)
  calc
    _ ≤ Nat.card (Σ e : {p : Fin v × Fin v // G.Adj p.1 p.2},
      {f : Fin v → Fin n // f e.val.1 = f e.val.2}) := Nat.card_le_card_of_injective encode hinj
    _ = ∑ e : {p : Fin v × Fin v // G.Adj p.1 p.2},
      Nat.card {f : Fin v → Fin n // f e.val.1 = f e.val.2} := Nat.card_sigma
    _ ≤ ∑ _e : {p : Fin v × Fin v // G.Adj p.1 p.2}, n^(v-1) :=
      Finset.sum_le_sum fun e _ => collision_card_bound _ _ e.property.ne
    _ = Nat.card {p : Fin v × Fin v // G.Adj p.1 p.2} * n^(v-1) := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ v^2*n^(v-1) := Nat.mul_le_mul_right _ hcard

private theorem idealCount_homCount_diff {v n : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ) :
    homCount G (tGraph beta q n) ≤ idealCount G (vertexClass beta q n) ∧
    idealCount G (vertexClass beta q n) - homCount G (tGraph beta q n) ≤ v^2*n^(v-1) := by
  classical
  let A := (Finset.univ : Finset (Fin v → Fin n)).filter
    (fun f => admissible G (vertexClass beta q n ∘ f))
  let H := (Finset.univ : Finset (Fin v → Fin n)).filter (homPredicate G beta q)
  have hHA : H ⊆ A := by
    intro f hf
    simp only [H,Finset.mem_filter,Finset.mem_univ,true_and] at hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hom_admissible G beta q f hf⟩
  have hHC : H.card = homCount G (tGraph beta q n) := by
    rw [homCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext f
    simp [H,homPredicate]
  have hAC : A.card = idealCount G (vertexClass beta q n) := by
    simp [A,idealCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hBC : (A \ H).card = Nat.card {f : Fin v → Fin n // badPredicate G beta q f} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext f
    simp only [A, H, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, true_and]
    rfl
  refine ⟨by rw [←hHC,←hAC];exact Finset.card_le_card hHA, ?_⟩
  rw [←hAC,←hHC,←Finset.card_sdiff_of_subset hHA,hBC]
  exact bad_count_bound G beta q

private theorem idealCount_ratio_limit {v : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ)
    (hb : beta ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    Tendsto (fun n : ℕ => (idealCount G (vertexClass beta q n) : ℝ)/(n : ℝ)^v)
      atTop (𝓝 (weightingSum G beta q)) := by
  classical
  have heq (n : ℕ) : (idealCount G (vertexClass beta q n) : ℝ)/(n : ℝ)^v =
      ∑ c : Fin v → Fin 3, if admissible G c then
        ∏ i, (classSize beta q n (c i) : ℝ)/(n : ℝ) else 0 := by
    rw [idealCount_split,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : admissible G c
    · simp only [hc,if_pos,Nat.cast_prod,classSize]
      rw [Finset.prod_div_distrib]
      simp
    · simp [hc]
  simp_rw [heq]
  unfold weightingSum
  apply tendsto_finsetSum
  intro c _
  by_cases hc : admissible G c
  · simp only [hc,if_pos]
    apply tendsto_finsetProd
    intro i _
    exact classSize_ratio_limit beta q hb hq (c i)
  · simp only [hc,if_neg]
    exact tendsto_const_nhds

private theorem collision_error_limit (v : ℕ) :
    Tendsto (fun n : ℕ => ((v : ℝ)^2*(n : ℝ)^(v-1))/(n : ℝ)^v)
      atTop (𝓝 (0 : ℝ)) := by
  cases v with
  | zero => simp
  | succ v =>
    have h := (tendsto_const_nhds (x := ((v+1 : ℕ) : ℝ)^2)).mul
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Nat.add_sub_cancel,pow_succ]
    field_simp

theorem counting_limit {v : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ)
    (hb : beta ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    Tendsto (fun n : ℕ => (homCount G (tGraph beta q n) : ℝ)/(n : ℝ)^v)
      atTop (𝓝 (weightingSum G beta q)) := by
  classical
  have hI := idealCount_ratio_limit G beta q hb hq
  have hE := collision_error_limit v
  have hL := hI.sub hE
  simp only [sub_zero] at hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hI ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hnvp : 0 < (n : ℝ)^v := pow_pos hnpos _
    obtain ⟨hle,hbd⟩ := idealCount_homCount_diff G beta q (n := n)
    have hbdr : ((idealCount G (vertexClass beta q n) - homCount G (tGraph beta q n) : ℕ) : ℝ)
        ≤ (v : ℝ)^2*(n : ℝ)^(v-1) := by exact_mod_cast hbd
    rw [Nat.cast_sub hle] at hbdr
    have hh := div_le_div_of_nonneg_right hbdr hnvp.le
    rw [sub_div] at hh
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hle := (idealCount_homCount_diff G beta q (n := n)).1
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (pow_nonneg hnpos.le _)

theorem tDens_eq_weightingSum {v : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ)
    (hb : beta ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    tDens G beta q = weightingSum G beta q :=
  (counting_limit G beta q hb hq).limUnder_eq

end DaySarkar.ThreeClass
end

noncomputable section
open Finset Filter
open scoped Topology
namespace DaySarkar
open ThreeClass
open scoped Classical

variable {v n : ℕ}

def edges (H : SimpleGraph (Fin n)) : ℝ :=
  (Nat.card {a : Fin n × Fin n // H.Adj a.1 a.2} : ℝ) / (n : ℝ)^2

def density (G : SimpleGraph (Fin v)) (H : SimpleGraph (Fin n)) : ℝ :=
  (homCount G H : ℝ)/(n : ℝ)^v

def profile (G : SimpleGraph (Fin v)) : Set (ℝ × ℝ) :=
  {p | ∃ (k : ℕ) (H : SimpleGraph (Fin k)), 0 < k ∧ p = (edges H, density G H)}

theorem edge_hom (H : SimpleGraph (Fin n)) :
    density (⊤ : SimpleGraph (Fin 2)) H = edges H := by
  let E : {f : Fin 2 → Fin n // ∀ i j, (⊤ : SimpleGraph (Fin 2)).Adj i j → H.Adj (f i) (f j)} ≃
          {a : Fin n × Fin n // H.Adj a.1 a.2} :=
    { toFun := fun f => ⟨(f.val 0, f.val 1), f.property 0 1 (by simp)⟩
      invFun := fun a => ⟨![a.val.1, a.val.2], by
        intro i j h
        fin_cases i <;> fin_cases j
        · simp at h
        · exact a.property
        · exact a.property.symm
        · simp at h⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      right_inv := by intro a; rfl }
  unfold density homCount edges
  rw [Nat.card_congr E]

/-- The finite weighted density used in the fixed proposition. -/
def val3 (G : SimpleGraph (Fin v)) (b q : ℝ) : ℝ :=
  let r := 1 - Real.sqrt (1 - b * (1 - q ^ 2))
  let y := Real.sqrt b * q
  let w := fun c : Fin 3 => if c.val = 0 then r else if c.val = 1 then y else Real.sqrt (1 - b * (1 - q ^ 2)) - y
  ∑ c : Fin v → Fin 3, if ∀ i j, G.Adj i j → (c i).val + (c j).val ≤ 2 then
    ∏ i, w (c i) else 0

theorem as_weight (G : SimpleGraph (Fin v)) (b q : ℝ) :
    val3 G b q = weightingSum G b q := by
  unfold val3 weightingSum
  refine Finset.sum_congr rfl fun c _ => ?_
  have heq : (∀ i j, G.Adj i j → (c i).val + (c j).val ≤ 2) ↔ admissible G c := by
    have hw (a d : Fin 3) : (a.val + d.val ≤ 2) ↔ independentWeight a + independentWeight d ≤ 1 := by
      fin_cases a <;> fin_cases d <;> norm_num [independentWeight]
    simp only [admissible,hw]
  simp only [heq]
  split
  · apply Finset.prod_congr rfl
    intro i _
    generalize c i = a
    fin_cases a <;> norm_num [colourWeight,bW,rW,yW]
  · rfl

theorem edge_value (b q : ℝ) (hb : b ∈ Set.Icc 0 1) (_hq : q ∈ Set.Icc 0 1) :
    val3 (⊤ : SimpleGraph (Fin 2)) b q = b := by
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun c => (c 0,c 1)
      invFun := fun p => ![p.1,p.2]
      left_inv := by intro c; funext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl }
  let r := 1 - Real.sqrt (1-b*(1-q^2))
  let y := Real.sqrt b * q
  let w := fun c : Fin 3 => if c.val = 0 then r else if c.val = 1 then y else Real.sqrt (1-b*(1-q^2))-y
  let h := fun p : Fin 3 × Fin 3 => if p.1.val + p.2.val ≤ 2 then w p.1 * w p.2 else 0
  have h1 : val3 (⊤ : SimpleGraph (Fin 2)) b q = ∑ p, h p := by
    unfold val3
    refine Fintype.sum_equiv e _ h fun c => ?_
    change _ = h (c 0,c 1)
    simp [Fin.forall_fin_two, Fin.prod_univ_two, h, w, y, r, add_comm (c 1).val (c 0).val]
  have h2 : (∑ p, h p) = 2*r - r^2 + y^2 := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_succ, h, w]
    unfold r
    ring
  have hs : 0 ≤ 1-b*(1-q^2) := by nlinarith [hb.1,hb.2,sq_nonneg q]
  rw [h1,h2]
  unfold y r
  rw [mul_pow, Real.sq_sqrt hb.1]
  nlinarith [Real.sq_sqrt hs]

theorem achievable (G : SimpleGraph (Fin v)) {b q : ℝ} (hb : b ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) : (b,val3 G b q) ∈ closure (profile G) := by
  have h1 := counting_limit (⊤ : SimpleGraph (Fin 2)) b q hb hq
  rw [← as_weight,edge_value b q hb hq] at h1
  have h2 := counting_limit G b q hb hq
  rw [← as_weight] at h2
  apply mem_closure_of_tendsto (h1.prodMk_nhds h2)
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact ⟨k, tGraph b q k, hk, Prod.ext (edge_hom _) rfl⟩

theorem density_le_one (G : SimpleGraph (Fin v)) (H : SimpleGraph (Fin n)) (hn : 0 < n) :
    density G H ≤ 1 := by
  have h : homCount G H ≤ Nat.card (Fin v → Fin n) :=
    Nat.card_le_card_of_injective (fun f => f.val) Subtype.val_injective
  have hh : homCount G H ≤ n^v := by simpa [Nat.card_eq_fintype_card] using h
  exact (div_le_one (by positivity : 0 < (n : ℝ)^v)).mpr (by exact_mod_cast hh)

def fiber (G : SimpleGraph (Fin v)) (b : ℝ) := {d : ℝ | (b,d) ∈ closure (profile G)}

theorem fiber_bound (G : SimpleGraph (Fin v)) (b : ℝ) : BddAbove (fiber G b) := by
  have hc : closure (profile G) ⊆ {p : ℝ × ℝ | p.2 ≤ 1} := by
    refine closure_minimal ?_ (isClosed_le continuous_snd continuous_const)
    rintro _ ⟨n,H,hn,rfl⟩
    exact density_le_one G H hn
  exact ⟨1, fun d hd => hc hd⟩

/-- The unconditional lower bound in the official question. -/
theorem lower (G : SimpleGraph (Fin v)) {b : ℝ} (hb : b ∈ Set.Icc 0 1) :
    sSup (val3 G b '' Set.Icc 0 1) ≤ sSup (fiber G b) := by
  refine csSup_le ?_ ?_
  · exact ⟨_,0,Set.left_mem_Icc.mpr zero_le_one,rfl⟩
  rintro _ ⟨q,hq,rfl⟩
  exact le_csSup (fiber_bound G b) (achievable G hb hq)

theorem val_cont (G : SimpleGraph (Fin v)) :
    Continuous (fun p : ℝ × ℝ => val3 G p.1 p.2) := by
  unfold val3
  apply continuous_finsetSum
  intro c _
  by_cases h : ∀ i j, G.Adj i j → (c i).val + (c j).val ≤ 2
  · simp only [ite_eq_left h]
    apply continuous_finsetProd
    intro i _
    by_cases h0 : (c i).val = 0
    · simp only [ite_eq_left h0]; fun_prop
    · by_cases h1 : (c i).val = 1
      · simp only [ite_eq_right h0,ite_eq_left h1]; fun_prop
      · simp only [ite_eq_right h0,ite_eq_right h1]; fun_prop
  · simp only [h]
    exact continuous_const

/-- A purely finite upper bound. It is enough to prove this without any
quantification over graphons or limits of graph sequences. -/
def FiniteUpper : Prop :=
  ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (n : ℕ) (H : SimpleGraph (Fin n)), 0 < n →
    ∃ q ∈ Set.Icc (0 : ℝ) 1, density G H ≤ val3 G (edges H) q

theorem upper_on_closure (hu : FiniteUpper) (G : SimpleGraph (Fin v))
    {b d : ℝ} (h : d ∈ fiber G b) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, d ≤ val3 G b q := by
  obtain ⟨x, hx, hc⟩ := mem_closure_iff_seq_limit.mp (show (b,d) ∈ closure (profile G) from h)
  have hn : ∀ i, ∃ q ∈ Set.Icc (0:ℝ) 1, (x i).2 ≤ val3 G (x i).1 q := by
    intro i
    obtain ⟨n,H,hn,he⟩ := hx i
    rw [he]
    exact hu v G n H hn
  choose q hq hd using hn
  obtain ⟨r,hr,φ,hφ,hrφ⟩ := isCompact_Icc.tendsto_subseq hq
  have hp := hc.comp hφ.tendsto_atTop
  have ht := ((val_cont G).tendsto (b,r)).comp (((continuous_fst.tendsto (b,d)).comp hp).prodMk_nhds hrφ)
  exact ⟨r,hr,le_of_tendsto_of_tendsto ((continuous_snd.tendsto (b,d)).comp hp) ht (Eventually.of_forall fun i => hd (φ i))⟩

/-- The equality for the two explicitly defined density sets. -/
def ExtremalIdentity : Prop := ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (b : ℝ),
  b ∈ Set.Icc (0:ℝ) 1 → sSup (fiber G b) = sSup (val3 G b '' Set.Icc (0:ℝ) 1)

theorem reduction (hu : FiniteUpper) : ExtremalIdentity := by
  intro v G b hb
  change sSup (fiber G b) = sSup (val3 G b '' Set.Icc (0:ℝ) 1)
  apply le_antisymm _ (lower G hb)
  refine csSup_le ?_ ?_
  · exact ⟨_, achievable G hb (Set.left_mem_Icc.mpr zero_le_one)⟩
  · intro d hd
    obtain ⟨q,hq,h⟩ := upper_on_closure hu G hd
    have hbd : BddAbove (val3 G b '' Set.Icc (0:ℝ) 1) := by
      apply (fiber_bound G b).mono
      rintro _ ⟨r,hr,rfl⟩
      exact achievable G hb hr
    exact h.trans (le_csSup hbd ⟨q,hq,rfl⟩)

theorem continuous_slice (f : ℝ → ℝ → ℝ) (b : ℝ)
    (h : Continuous (fun x : ℝ × ℝ => f x.1 x.2)) : Continuous (f b) :=
  h.comp (show Continuous (fun p : ℝ => (b,p)) from continuous_const.prodMk continuous_id)

/-- This finite formulation is also necessary. -/
theorem finite_iff : FiniteUpper ↔ ExtremalIdentity := by
  refine ⟨reduction, ?_⟩
  intro h v G n H hn
  have hb : edges H ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by unfold edges; positivity, ?_⟩
    rw [← edge_hom]
    exact density_le_one _ H hn
  unfold ExtremalIdentity at h
  have hs := h v G (edges H) hb
  change sSup (fiber G (edges H)) = sSup (val3 G (edges H) '' Set.Icc (0:ℝ) 1) at hs
  have hcont := continuous_slice (val3 G) (edges H) (val_cont G)
  obtain ⟨q,hq,he⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hcont.continuousOn
  refine ⟨q,hq,?_⟩
  have hm : density G H ∈ fiber G (edges H) := subset_closure (show (edges H, density G H) ∈ profile G
    from ⟨n,H,hn,rfl⟩)
  exact (le_csSup (fiber_bound G (edges H)) hm).trans_eq (hs.trans he)

/-- A finite weighted host, allowing diagonal cells. -/
def countW {A : Type*} [Fintype A] (G : SimpleGraph (Fin v)) (R : A → A → Prop)
    (w : A → ℝ) : ℝ := ∑ f : Fin v → A,
  if ∀ i j, G.Adj i j → R (f i) (f j) then ∏ i, w (f i) else 0

theorem uniform_host (G : SimpleGraph (Fin v)) (H : SimpleGraph (Fin n)) :
    countW G H.Adj (fun _ => (n:ℝ)⁻¹) = density G H := by
  let P (f : Fin v → Fin n) := ∀ i j, G.Adj i j → H.Adj (f i) (f j)
  have h : (univ.filter P).card = homCount G H := by
    unfold homCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold countW density
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [prod_const,card_univ,Fintype.card_fin,inv_pow,div_eq_mul_inv]
  rw [← h]

theorem three_host (G : SimpleGraph (Fin v)) (b q : ℝ) :
    val3 G b q = countW G (fun i j : Fin 3 => i.val + j.val ≤ 2) (colourWeight b q) := by
  rw [as_weight]
  unfold weightingSum countW
  refine Finset.sum_congr rfl fun c _ => ?_
  have hw (a d : Fin 3) : (a.val + d.val ≤ 2) ↔ independentWeight a + independentWeight d ≤ 1 := by
    fin_cases a <;> fin_cases d <;> norm_num [independentWeight]
  simp only [admissible,hw]
  have irr (p : Prop) (d e : Decidable p) (a : ℝ) : @ite ℝ p d a 0 = @ite ℝ p e a 0 := by
    rw [Subsingleton.elim d e]
  apply irr


end DaySarkar
end


/- Weighted independent sets for the second mass variation. -/
open Finset Filter
open scoped Topology
noncomputable section
namespace DaySarkar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices which can be inserted into a face of a finite complex. -/
def free (S : Finset (Finset V)) (I : Finset V) : Finset V :=
  univ.filter fun v => v ∉ I ∧ insert v I ∈ S

/-- Pair a deletion with its inverse insertion. No normalization is needed. -/
theorem pairSum (S : Finset (Finset V))
    (down : ∀ I ∈ S, ∀ v ∈ I, I.erase v ∈ S)
    (w : Finset V → ℝ) (z : ℝ)
    (ratio : ∀ I ∈ S, ∀ v ∈ I, w I = z * w (I.erase v))
    (f : Finset V → ℝ) :
    ∑ I ∈ S, w I * (∑ v ∈ I, f (I.erase v)) =
      ∑ I ∈ S, w I * (z * (free S I).card * f I) := by
  classical
  have per (v : V) :
      ∑ I ∈ S with v ∈ I, w I * f (I.erase v) =
      ∑ J ∈ S with v ∈ free S J, w J * (z * f J) := by
    refine Finset.sum_bij (fun I _ => I.erase v) ?_ ?_ ?_ ?_
    · intro I hI
      obtain ⟨h, hv⟩ := mem_filter.mp hI
      exact mem_filter.mpr ⟨down I h v hv, by simp [free, insert_erase hv, h]⟩
    · intro I hI J hJ he
      simpa only [insert_erase (mem_filter.mp hI).2, insert_erase (mem_filter.mp hJ).2]
        using congrArg (insert v) he
    · intro J hJ
      obtain ⟨_, hv⟩ := mem_filter.mp hJ
      obtain ⟨hn, hi⟩ := (mem_filter.mp hv).2
      exact ⟨insert v J, mem_filter.mpr ⟨hi, mem_insert_self ..⟩, erase_insert hn⟩
    · intro I hI
      obtain ⟨h, hv⟩ := mem_filter.mp hI
      rw [ratio I h v hv]
      ring
  have p := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => per v)
  simp only [sum_filter] at p
  rw [sum_comm, Finset.sum_comm (s := (univ : Finset V))] at p
  refine Eq.trans ?_ (Eq.trans p ?_)
  · refine Finset.sum_congr rfl fun I _ => ?_
    rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun I _ => ?_
    rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    ring

variable (G : SimpleGraph V)

def sets : Finset (Finset V) := by
  classical
  exact univ.filter fun I => ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j

def nbr (I : Finset V) : Finset V := by
  classical
  exact univ.filter fun j => ∃ i ∈ I, G.Adj i j

@[simp] theorem mem_sets {I : Finset V} :
    I ∈ sets G ↔ ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j := by
  classical
  simp [sets]

omit [DecidableEq V] in
@[simp] theorem mem_nbr {I : Finset V} {j : V} :
    j ∈ nbr G I ↔ ∃ i ∈ I, G.Adj i j := by
  classical
  simp [nbr]

theorem down (I : Finset V) (h : I ∈ sets G) (v : V) (_ : v ∈ I) :
    I.erase v ∈ sets G := by
  exact (mem_sets G).2 fun i hi j hj =>
    (mem_sets G).1 h i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)

theorem free_card (I : Finset V) (h : I ∈ sets G) :
    ((free (sets G) I).card : ℝ) + I.card + (nbr G I).card = Fintype.card V := by
  have hi := (mem_sets G).mp h
  have dis : Disjoint I (nbr G I) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hn
    obtain ⟨i, hI, he⟩ := (mem_nbr G).mp hn
    exact hi i hI j hj he
  have hf : free (sets G) I = (I ∪ nbr G I)ᶜ := by
    ext v
    simp only [free, mem_filter, mem_univ, true_and, mem_compl, mem_union, not_or,
      mem_nbr, mem_sets]
    refine and_congr_right fun _ => ⟨fun hh ⟨i, hii, ha⟩ =>
      hh i (mem_insert_of_mem hii) v (mem_insert_self ..) ha, ?_⟩
    intro hh i hii j hj
    rcases mem_insert.mp hii with rfl | hi'
    · rcases mem_insert.mp hj with rfl | hj'
      · exact G.loopless.irrefl _
      · exact fun ha => hh ⟨j,hj',ha.symm⟩
    · rcases mem_insert.mp hj with rfl | hj'
      · exact fun ha => hh ⟨i,hi',ha⟩
      · exact hi i hi' j hj'
  have hc := Finset.card_add_card_compl (I ∪ nbr G I)
  rw [card_union_of_disjoint dis, ← hf] at hc
  exact_mod_cast (show (free (sets G) I).card + I.card + (nbr G I).card =
    Fintype.card V by omega)

/-- A vertex of the neighborhood is lost on removing at most one member of I. -/
theorem loss_le (I : Finset V) :
    (∑ i ∈ I, ((nbr G I).card - ((nbr G (I.erase i)).card : ℝ))) ≤ (nbr G I).card := by
  let lost (i : V) := nbr G I \ nbr G (I.erase i)
  have hd : (I : Set V).PairwiseDisjoint lost := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨hn, hn1⟩ := mem_sdiff.mp hx
    obtain ⟨v,hv,ha⟩ := (mem_nbr G).mp hn
    by_cases hi : v = i
    · exact (mem_sdiff.mp hx').2 ((mem_nbr G).mpr ⟨v, mem_erase.mpr ⟨hi.trans_ne hne, hv⟩, ha⟩)
    · exact hn1 ((mem_nbr G).mpr ⟨v,mem_erase.mpr ⟨hi,hv⟩,ha⟩)
  have hsub : I.biUnion lost ⊆ nbr G I :=
    Finset.biUnion_subset.mpr fun _ _ _ hx => (mem_sdiff.mp hx).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd] at hc
  calc
    _ = ∑ i ∈ I, ((lost i).card : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have hss : nbr G (I.erase i) ⊆ nbr G I := by
        intro j hj
        obtain ⟨a,h1,h2⟩ := (mem_nbr G).mp hj
        exact (mem_nbr G).mpr ⟨a,mem_of_mem_erase h1,h2⟩
      exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (card_sdiff_add_card_eq_card hss).symm)
    _ ≤ _ := by exact_mod_cast hc

def gap (I : Finset V) : ℝ := (I.card : ℝ) - (nbr G I).card

theorem gap_erase (I : Finset V) :
    gap G I ≤ ∑ i ∈ I, (gap G I - gap G (I.erase i)) := by
  have h : ∀ i ∈ I, gap G I - gap G (I.erase i) =
      1 - ((nbr G I).card - ((nbr G (I.erase i)).card : ℝ)) := by
    intro i hi
    have he : (((I.erase i).card : ℝ) + 1) = I.card := by
      exact_mod_cast card_erase_add_one hi
    unfold gap
    linarith
  rw [sum_congr rfl h, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  exact sub_le_sub_left (loss_le G I) _

/-- k is the order of the induced graph after the isolated vertices have been dropped. -/
def wt (I : Finset V) (z : ℝ) : ℝ :=
  z ^ I.card / Real.sqrt (1 + 2 * z) ^ Fintype.card V

def score (I : Finset V) (z : ℝ) : ℝ :=
  (1 + 2*z) * I.card - z * Fintype.card V

def part (z : ℝ) : ℝ := ∑ I ∈ sets G, wt I z

def slopeSum (z : ℝ) : ℝ := ∑ I ∈ sets G, wt I z * gap G I

def scaled (z : ℝ) : ℝ := (1+2*z)/z * slopeSum G z

omit [DecidableEq V] in
theorem wt_nonneg (I : Finset V) {z : ℝ} (hz : 0 < z) : 0 ≤ wt I z := by
  unfold wt
  positivity

theorem swap (z : ℝ) (f : Finset V → ℝ) :
    ∑ I ∈ sets G, wt I z * (∑ i ∈ I, (f I - f (I.erase i))) =
    ∑ I ∈ sets G, wt I z * ((I.card - z * (free (sets G) I).card) * f I) := by
  have h := pairSum (sets G) (down G) (fun I => wt I z) z (by
    intro I _ v hv
    unfold wt
    rw [← card_erase_add_one hv, pow_succ]
    ring) f
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub, sub_mul]
  rw [h]

theorem score_eq {I : Finset V} (h : I ∈ sets G) (z : ℝ) :
    score I z = z * gap G I + (I.card - z * (free (sets G) I).card) := by
  unfold score gap
  rw [← free_card G I h]
  ring

theorem powerRule {f : ℝ → ℝ} {x a : ℝ} (df : HasDerivAt f a x)
    (hf : f x ≠ 0) (k : ℕ) :
    HasDerivAt (fun u => f u ^ k) (f x ^ k * k * a / f x) x := by
  convert df.pow k using 1
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, pow_succ]; field_simp

omit [DecidableEq V] in
theorem wtDeriv (I : Finset V) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (wt I) (wt I z * score I z / (z * (1+2*z))) z := by
  have hL : 0 < 1 + 2*z := by positivity
  have hs : 0 < Real.sqrt (1+2*z) := Real.sqrt_pos.mpr hL
  have dr : HasDerivAt (fun u : ℝ => Real.sqrt (1+2*u)) (1 / Real.sqrt (1+2*z)) z := by
    have dL : HasDerivAt (fun u : ℝ => 1+2*u) 2 z := by
      simpa using ((hasDerivAt_id' z).const_mul (2:ℝ)).const_add 1
    convert dL.sqrt hL.ne' using 1
    field_simp
  have da := powerRule (hasDerivAt_id' z) hz.ne' I.card
  have db := powerRule dr hs.ne' (Fintype.card V)
  have db' : HasDerivAt (fun u : ℝ => Real.sqrt (1+2*u) ^ Fintype.card V)
      (Real.sqrt (1+2*z) ^ Fintype.card V * Fintype.card V / (1+2*z)) z := by
    convert db using 1
    rw [show ∀ t : ℝ, t * (1 / Real.sqrt (1+2*z)) / Real.sqrt (1+2*z) =
      t / (1+2*z) from fun t => by rw [mul_one_div, div_div,
        ← sq, Real.sq_sqrt hL.le]]
  convert da.div db' (pow_ne_zero _ hs.ne') using 1
  · rfl
  unfold wt score
  field_simp

theorem partDeriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt (part G) (slopeSum G z / (1+2*z)) z := by
  have h0 := swap G z (fun _ => 1)
  simp only [sub_self, sum_const_zero, mul_zero, sum_const_zero, mul_one] at h0
  have h := HasDerivAt.fun_sum (u := sets G) (fun I _ => wtDeriv I hz)
  convert h using 1
  · rfl
  unfold slopeSum
  rw [← Finset.sum_div, div_eq_div_iff (by positivity) (by positivity)]
  rw [Finset.sum_congr (s₁ := sets G) (f := fun I => wt I z * score I z) rfl
    (fun I hi => congrArg (wt I z * ·) (score_eq G hi z))]
  simp only [mul_add (wt _ z) (z * gap G _) _, sum_add_distrib, ← h0, add_zero]
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Differentiating a rescaled first derivative avoids a strictness assumption.
This also covers matchings and cliques. -/
def numerator (z : ℝ) : ℝ :=
  ∑ I ∈ sets G, wt I z * ((score I z - 1) * gap G I)

theorem numerator_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ numerator G z := by
  have h := swap G z (gap G)
  have hs : ∑ I ∈ sets G, wt I z * gap G I ≤
      ∑ I ∈ sets G, wt I z * ((I.card - z * (free (sets G) I).card) * gap G I) := by
    rw [← h]
    exact Finset.sum_le_sum fun I _ =>
      mul_le_mul_of_nonneg_left (gap_erase G I) (wt_nonneg I hz)
  apply le_trans (sub_nonneg.mpr hs)
  rw [← sum_sub_distrib]
  refine Finset.sum_le_sum fun I hi => ?_
  rw [score_eq G hi, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg I hz)
  nlinarith [mul_nonneg hz.le (sq_nonneg (gap G I))]

theorem scaledDeriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt (scaled G) (numerator G z / z^2) z := by
  have hd : HasDerivAt (fun u : ℝ => (1 + 2*u)/u) (-1/z^2) z := by
    have hl : HasDerivAt (fun u : ℝ => 1 + 2*u) 2 z := by
      simpa using ((hasDerivAt_id' z).const_mul (2:ℝ)).const_add 1
    convert hl.div (hasDerivAt_id' z) hz.ne' using 1
    ring
  have hs := HasDerivAt.fun_sum (u := sets G) (fun I _ => (wtDeriv I hz).mul_const (gap G I))
  convert hd.fun_mul hs using 1
  · rfl
  unfold numerator
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hp : 0 < 1 + 2*z := by positivity
  field_simp
  ring

theorem scaled_mono : MonotoneOn (scaled G) (Set.Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ)) _
    (f' := fun x => numerator G x / x^2)
  · intro x hx
    exact (scaledDeriv G (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact div_nonneg (numerator_nonneg G (interior_subset hx)) (sq_nonneg _)
  · exact fun x hx => (scaledDeriv G hx).continuousAt.continuousWithinAt

/-- A common positive factor for the derivative permits arbitrary nonnegative
mixtures, including mixtures of graphs of different orders. -/
def Curve (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ ∃ D : ℝ → ℝ, MonotoneOn D (Set.Ioi 0) ∧
    ∀ z : ℝ, 0 < z → HasDerivAt f (z / (1+2*z)^2 * D z) z

theorem part_curve : Curve (part G) := by
  refine ⟨?_, scaled G, scaled_mono G, ?_⟩
  · unfold part wt
    refine continuousOn_finsetSum _ fun I _ x hx => ?_
    have hx' : 0 ≤ x := hx
    apply ContinuousAt.continuousWithinAt
    have hn : ContinuousAt (fun y : ℝ => y ^ I.card) x := by fun_prop
    have hd : ContinuousAt (fun y : ℝ => Real.sqrt (1+2*y) ^ Fintype.card V) x := by fun_prop
    have hp : 0 < Real.sqrt (1+2*x) ^ Fintype.card V := by positivity
    exact hn.div hd hp.ne'
  · intro z hz
    have hp : 0 < 1+2*z := by positivity
    convert partDeriv G hz using 1
    unfold scaled
    field_simp

theorem Curve.mix {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Curve (f i)) (hc : ∀ i ∈ s, 0 ≤ c i) :
    Curve (fun z => ∑ i ∈ s, c i * f i z) := by
  classical
  have hp : ∀ i, ∃ D : ℝ → ℝ, i ∈ s → MonotoneOn D (Set.Ioi 0) ∧
      ∀ z : ℝ, 0 < z → HasDerivAt (f i) (z / (1+2*z)^2 * D z) z := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨D,h⟩ := (hf i hi).2
      exact ⟨D,fun _ => h⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose D hD using hp
  refine ⟨?_, fun z => ∑ i ∈ s, c i * D i z, ?_, ?_⟩
  · exact continuousOn_finsetSum _ fun i hi => continuousOn_const.mul (hf i hi).1
  · intro x hx y hy hxy
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left ((hD i hi).1 hx hy hxy) (hc i hi)
  · intro z hz
    convert HasDerivAt.fun_sum (u := s)
      (fun i hi => ((hD i hi).2 z hz).const_mul (c i)) using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The maximum on a closed interval occurs at an endpoint. -/
theorem Curve.endpoints {f : ℝ → ℝ} (hf : Curve f) {a x b : ℝ}
    (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) : f x ≤ max (f a) (f b) := by
  rcases hax.eq_or_lt with rfl|hax
  · exact le_max_left ..
  rcases hxb.eq_or_lt with rfl|hxb
  · exact le_max_right ..
  obtain ⟨hc,D,hm,hd⟩ := hf
  have mvt {l r : ℝ} (h : l < r) (hl : 0 ≤ l) :=
    exists_hasDerivAt_eq_slope f (fun z => z / (1+2*z)^2 * D z) h
      (hc.mono fun _ hu => le_trans hl hu.1) (fun t ht => hd t (hl.trans_lt ht.1))
  obtain ⟨u,hu,du⟩ := mvt hax ha
  obtain ⟨v,hv,dv⟩ := mvt hxb (ha.trans hax.le)
  have hu0 := ha.trans_lt hu.1
  have huv := hu.2.trans hv.1
  have hv0 := hu0.trans huv
  by_contra! h
  have hu' : 0 < u/(1+2*u)^2 * D u := by
    rw [du]
    exact div_pos (sub_pos.mpr ((le_max_left ..).trans_lt h)) (sub_pos.mpr hax)
  have hv' : v/(1+2*v)^2 * D v < 0 := by
    rw [dv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr ((le_max_right ..).trans_lt h)) (sub_pos.mpr hxb)
  have Dpos := pos_of_mul_pos_right hu' (by positivity)
  exact (not_lt_of_ge (mul_nonneg (by positivity) (Dpos.le.trans (hm hu0 hv0 huv.le)))) hv'

/-- Endpoint principle for the entire independent-set expansion.
The index labels which vertices were assigned to the universal class. -/
theorem fourToThree {ι : Type*} (s : Finset ι) (T : ι → Type*)
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (F : ∀ i, SimpleGraph (T i)) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    {x b : ℝ} (hx : 0 ≤ x) (hb : x ≤ b) :
    (∑ i ∈ s, c i * part (F i) x) ≤
      max (∑ i ∈ s, c i * part (F i) 0) (∑ i ∈ s, c i * part (F i) b) :=
  (Curve.mix s (fun i => part (F i)) c (fun i _ => part_curve (F i)) hc).endpoints
    (le_refl 0) hx hb

/-- Along the first variation (x,y) ↦ (x exp t, y exp (-t)), each
admissible assignment contributes a nonnegative multiple of an exponential. -/
theorem corner {ι : Type*} (s : Finset ι) (c : ι → ℝ) (p q : ι → ℕ)
    (hc : ∀ i ∈ s, 0 ≤ c i) {x y A B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxA : x ≤ A) (hyB : y ≤ B) :
    let h := fun a b : ℝ => ∑ i ∈ s, c i * a ^ p i * b ^ q i
    h x y ≤ max (h (x*y/B) B) (h A (x*y/A)) := by
  intro h
  have ha := hx.trans_le hxA
  have hb := hy.trans_le hyB
  let f (t : ℝ) := h (x*Real.exp t) (y*Real.exp (-t))
  have hf : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro t _ u _ a b ha' hb' hab
    simp only [f,h,smul_eq_mul, Finset.mul_sum, ← sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    let m : ℝ := (p i : ℝ) - q i
    have he (r : ℝ) : c i * (x*Real.exp r) ^ p i * (y*Real.exp (-r)) ^ q i =
        c i * x^p i * y^q i * Real.exp (m*r) := by
      rw [show m*r = p i * r + q i * (-r) by unfold m; ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, mul_pow, mul_pow]
      ring
    rw [he, he, he]
    have hav := convexOn_exp.2 (Set.mem_univ (m*t)) (Set.mem_univ (m*u)) ha' hb' hab
    simp only [smul_eq_mul] at hav
    rw [show m*(a*t + b*u) = a*(m*t) + b*(m*u) by ring]
    have hci := hc i hi
    exact (mul_le_mul_of_nonneg_left hav (show 0 ≤ c i * x^p i * y^q i by positivity)).trans_eq
      (by ring)
  have hh : (0 : ℝ) ∈ Set.Icc (Real.log (y/B)) (Real.log (A/x)) := by
    exact ⟨Real.log_nonpos (by positivity) ((div_le_one hb).mpr hyB),
      Real.log_nonneg ((one_le_div hx).mpr hxA)⟩
  have hh' := hf.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) hh
  unfold f at hh'
  rw [neg_zero, Real.exp_zero, mul_one, mul_one, Real.exp_neg, Real.exp_neg,
    Real.exp_log (show 0 < y/B by positivity), Real.exp_log (show 0 < A/x by positivity),
    show x*(y/B) = x*y/B by ring, show y*(y/B)⁻¹ = B by field_simp,
    show x*(A/x) = A by field_simp, show y*(A/x)⁻¹ = x*y/A by field_simp] at hh'
  exact hh'

/-- Every allowed pair of universal and clique masses is covered by q in [0,1]. -/
theorem parameterize {d u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hs : d+u ≤ 1) :
    let b := 2*d-d^2+u^2
    ∃ q ∈ Set.Icc (0:ℝ) 1, ThreeClass.rW b q = d ∧ ThreeClass.yW b q = u ∧
      ThreeClass.bW b q = 1-d-u := by
  intro b
  have hle : u^2 ≤ b := by dsimp [b]; nlinarith
  have hb : 0 ≤ b := (sq_nonneg u).trans hle
  have hus : u ≤ Real.sqrt b := (Real.le_sqrt hu hb).mpr hle
  have he : Real.sqrt b * (u / Real.sqrt b) = u := by
    rcases (Real.sqrt_nonneg b).eq_or_lt with h | h
    · rw [← h,zero_mul]
      linarith
    · field_simp
  refine ⟨u / Real.sqrt b, ⟨by positivity, ?_⟩, ?_⟩
  · rcases (Real.sqrt_nonneg b).eq_or_lt with h | h
    · simp [← h]
    · exact (div_le_one h).mpr hus
  · have hu2 := congrArg (fun a : ℝ => a^2) he
    rw [mul_pow, Real.sq_sqrt hb] at hu2
    have hh : 1-b*(1-(u/Real.sqrt b)^2) = (1-d)^2 := by
      rw [mul_one_sub,hu2]
      dsimp [b]
      ring
    unfold ThreeClass.rW ThreeClass.yW ThreeClass.bW
    rw [hh, Real.sqrt_sq (by linarith : 0 ≤ 1-d),he]
    exact ⟨by ring,rfl,rfl⟩

/-- unnormalised count after deleting isolated vertices. -/
def splitCount (a v : ℝ) : ℝ :=
  ∑ I ∈ sets G, a^I.card * v^(Fintype.card V-I.card)

theorem split_eq {a v R : ℝ} (hv : 0 < v) (hr : 0 < R) (he : R = v^2+2*a*v) :
    splitCount G a v = Real.sqrt R ^ Fintype.card V * part G (a/v) := by
  have h : Real.sqrt R = v * Real.sqrt (1+2*(a/v)) := by
    rw [show R = v^2 * (1+2*(a/v)) by rw [he]; field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hv.le]
  have hn : 0 < 1+2*(a/v) := by
    rw [show 1+2*(a/v) = R/v^2 by rw [he]; field_simp]
    positivity
  unfold splitCount part wt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hh := Finset.card_le_univ I
  have hp : 0 < Real.sqrt (1+2*(a/v)) := Real.sqrt_pos.mpr hn
  rw [h, mul_pow, div_pow]
  generalize Real.sqrt (1+2*(a/v)) = s at hp ⊢
  field_simp
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hh]

/-- The actual endpoints of the mass variation. The left one removes the
independent side A. The right one absorbs all residual mass into A and V. -/
theorem split_endpoints {ι : Type*} (s : Finset ι) (T : ι → Type*)
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (F : ∀ i, SimpleGraph (T i)) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    {a v u : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (hm : a+v ≤ u) :
    let R := v^2+2*a*v
    let t := u - Real.sqrt (u^2-R)
    let B := fun x y : ℝ => ∑ i ∈ s, c i * splitCount (F i) x y
    0 < t ∧ t ≤ v ∧ Real.sqrt R ≤ u ∧ t^2 + 2*(u-t)*t = R ∧
      B a v ≤ max (B 0 (Real.sqrt R)) (B (u-t) t) := by
  intro R t B
  have hu : 0 < u := by linarith
  have hr : 0 < R := by unfold R; positivity
  have hu2 : (u-v)^2 ≤ u^2-R := by unfold R; nlinarith
  have hnn := (sq_nonneg _).trans hu2
  have hs := Real.sq_sqrt hnn
  have ht : 0 < t := by unfold t; nlinarith [Real.sqrt_nonneg (u^2-R)]
  have htv : t ≤ v := by unfold t; nlinarith [Real.sqrt_nonneg (u^2-R)]
  have hsR := Real.sq_sqrt hr.le
  have htR : t^2+2*(u-t)*t = R := by unfold t; nlinarith
  refine ⟨ht,htv,by nlinarith,htR,?_⟩
  let C := fun i => c i * Real.sqrt R ^ Fintype.card (T i)
  have hp (x y : ℝ) (hy : 0 < y) (h : R = y^2+2*x*y) :
      B x y = ∑ i ∈ s, C i * part (F i) (x/y) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold C
    rw [split_eq (F i) hy hr h, mul_assoc]
  have hratio : a/v ≤ (u-t)/t := by
    rw [div_le_div_iff₀ hv ht]
    nlinarith [mul_le_mul_of_nonneg_left htv ha, mul_le_mul_of_nonneg_right hm hv.le]
  rw [hp a v hv rfl, hp 0 (Real.sqrt R) (Real.sqrt_pos.mpr hr) (by linarith), zero_div,
    hp (u-t) t ht htR.symm]
  exact fourToThree s T F C (fun i hi => mul_nonneg (hc i hi) (by positivity))
    (div_nonneg ha hv.le) hratio

open scoped Classical

variable {n : ℕ} (H : SimpleGraph (Fin n))

/-- Partition a weighted finite set without changing the total weight. -/
theorem group_sum {A J : Type*} [Fintype A] [DecidableEq J] (s : Finset J)
    (P : A → Prop) (f : A → J) (w : A → ℝ) (hf : ∀ a, P a → f a ∈ s) :
    (∑ a, if P a then w a else 0) =
      ∑ j ∈ s, ∑ a, if P a ∧ f a = j then w a else 0 := by
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P a
  · simp [h,hf a h]
  · simp [h]

theorem box_sum {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (P : (A → B) → Prop) (Q : A → B → Prop) (w : B → ℝ)
    (h : ∀ f, P f ↔ ∀ i, Q i (f i)) :
    (∑ f : A → B, if P f then ∏ i, w (f i) else 0) =
      ∏ i, ∑ b, if Q i b then w b else 0 := by
  rw [Fintype.prod_sum (fun i b => if Q i b then w b else (0:ℝ))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_ite_zero]
  by_cases hf : P f
  · have hall := (h f).mp hf
    simp [hf,hall]
  · have hn := mt (h f).mpr hf
    simp [hf,hn]

def outer (f : Fin n → Fin 4) : Finset (Fin n) := univ.filter fun i => f i ≠ 0

def active (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun i => ∃ j ∈ S, H.Adj i j

def core (S : Finset (Fin n)) : SimpleGraph (active H S) :=
  H.induce (active H S : Set (Fin n))

def middle (S : Finset (Fin n)) (f : Fin n → Fin 4) : Finset (active H S) :=
  univ.filter fun i => f i.val = 2

def good (f : Fin n → Fin 4) : Prop := ∀ i j, H.Adj i j → (f i).val + (f j).val ≤ 3

def lifted (S : Finset (Fin n)) (I : Finset (active H S)) : Finset (Fin n) :=
  I.map (Function.Embedding.subtype _)

theorem lifted_mem {S : Finset (Fin n)} (I : Finset (active H S))
    {i : Fin n} (hi : i ∈ active H S) : i ∈ lifted H S I ↔ (⟨i,hi⟩ : active H S) ∈ I := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := mem_map.mp h
    exact (show a = (⟨i,hi⟩ : active H S) from Subtype.ext he) ▸ ha
  · intro h
    exact mem_map.mpr ⟨⟨i,hi⟩,h,rfl⟩

def allowed (S : Finset (Fin n)) (I : Finset (active H S)) (i : Fin n) (j : Fin 4) : Prop :=
  if i ∈ S then (if i ∈ active H S then (if i ∈ lifted H S I then j = 2 else j = 1)
    else j ≠ 0) else j = 0

theorem middle_indep (S : Finset (Fin n)) (f : Fin n → Fin 4) (h : good H f) :
    middle H S f ∈ sets (core H S) := by
  apply (mem_sets _).mpr
  intro i hi j hj he
  have hu := h i.val j.val he
  rw [(mem_filter.mp hi).2, (mem_filter.mp hj).2] at hu
  norm_num at hu

theorem allowed_iff (S : Finset (Fin n)) (I : Finset (active H S))
    (hI : I ∈ sets (core H S)) (f : Fin n → Fin 4) :
    ((good H f ∧ outer f = S) ∧ middle H S f = I) ↔ ∀ i, allowed H S I i (f i) := by
  constructor
  · rintro ⟨⟨hg,ho⟩, hm⟩
    have hs (i : Fin n) : i ∈ S ↔ f i ≠ 0 := by rw [← ho]; simp [outer]
    intro i
    unfold allowed
    split_ifs with hi ha hl
    · have hj := (lifted_mem H I ha).mp hl
      rw [← hm] at hj
      exact (mem_filter.mp hj).2
    · have hu : f i ≠ 2 := by
        intro h2
        apply hl
        rw [lifted_mem H I ha, ← hm]
        exact mem_filter.mpr ⟨mem_univ _,h2⟩
      obtain ⟨j,hj,he⟩ := (mem_filter.mp ha).2
      have h1 := (hs i).mp hi
      have h2 := (hs j).mp hj
      have h3 := hg i j he
      omega
    · exact (hs i).mp hi
    · exact not_ne_iff.mp (mt (hs i).mpr hi)
  · intro hall
    have hs (i : Fin n) : i ∈ S ↔ f i ≠ 0 := by
      have h := hall i
      by_cases hu : i ∈ S
      · rw [iff_true_intro hu, true_iff]
        simp only [allowed,hu,↓reduceIte] at h
        split_ifs at h <;> omega
      · simp [allowed,hu] at h
        simp [hu,h]
    have hc (i : Fin n) (hi : i ∈ active H S) :
        (f i = 1 ∨ f i = 2) ∧ (f i = 2 ↔ (⟨i,hi⟩ : active H S) ∈ I) := by
      have h := hall i
      simp only [allowed, (mem_filter.mp hi).1, hi, ↓reduceIte, lifted_mem H I hi] at h
      by_cases hiI : (⟨i,hi⟩ : active H S) ∈ I
      · simp [hiI] at h
        simp [hiI,h]
      · simp [hiI] at h
        simp [hiI,h]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i j he
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · have ai : i ∈ active H S := mem_filter.mpr ⟨hi,j,hj,he⟩
          have aj : j ∈ active H S := mem_filter.mpr ⟨hj,i,hi,he.symm⟩
          have hu := hc i ai
          have hv := hc j aj
          have hn : ¬(f i = 2 ∧ f j = 2) := fun h => (mem_sets _).mp hI _
            (hu.2.mp h.1) _ (hv.2.mp h.2) he
          omega
        · have hz := not_ne_iff.mp (mt (hs j).mpr hj)
          omega
      · have hz := not_ne_iff.mp (mt (hs i).mpr hi)
        omega
    · ext i
      simp [outer,hs]
    · ext i
      simp only [middle,mem_filter,mem_univ,true_and]
      exact (hc i.val i.property).2

def w4 (d v a l : ℝ) (i : Fin 4) : ℝ := ![d,v,a,l] i

theorem local_sum (S : Finset (Fin n)) (I : Finset (active H S))
    (d v a l : ℝ) (i : Fin n) :
    (∑ j : Fin 4, if allowed H S I i j then w4 d v a l j else 0) =
      if i ∈ S then (if i ∈ active H S then (if i ∈ lifted H S I then a else v)
      else v+a+l) else d := by
  by_cases hi : i ∈ S
  · by_cases ha : i ∈ active H S
    · by_cases hl : i ∈ lifted H S I <;> simp [allowed,hi,ha,hl,w4]
    · simp [allowed,hi,ha,w4,Fin.sum_univ_succ,add_assoc]
  · simp [allowed,hi,w4]

theorem prod_split {A : Type*} [DecidableEq A] (s t : Finset A) (h : t ⊆ s)
    (f : A → ℝ) (d : ℝ) :
    (∏ i ∈ s, if i ∈ t then f i else d) = (∏ i ∈ t, f i) * d^(s.card-t.card) := by
  rw [Finset.prod_ite, filter_mem_eq_inter, inter_eq_right.mpr h,
      show (s.filter fun i => i ∉ t) = s \ t by ext; simp, prod_const,card_sdiff_of_subset h]

def coeff (d u : ℝ) (S : Finset (Fin n)) : ℝ := d^(n-S.card) * u^(S.card-(active H S).card)

def four (d v a l : ℝ) : ℝ := countW H (fun i j : Fin 4 => i.val + j.val ≤ 3) (w4 d v a l)

theorem four_expand (d v a l : ℝ) :
    four H d v a l = ∑ S : Finset (Fin n), coeff H d (v+a+l) S * splitCount (core H S) a v := by
  let w (f : Fin n → Fin 4) := ∏ i, w4 d v a l (f i)
  have h : four H d v a l = ∑ f, if good H f then w f else 0 := by
    unfold four countW
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hh : good H f
    · rw [ite_eq_left hh]
      exact ite_eq_left hh
    · rw [ite_eq_right hh]
      exact ite_eq_right hh
  rw [h, group_sum univ (good H) outer w (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hg := group_sum (sets (core H S)) (fun f => good H f ∧ outer f = S) (middle H S) w
    (fun f hf => middle_indep H S f hf.1)
  refine Eq.trans ?_ (hg.trans ?_)
  · refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hh : good H f ∧ outer f = S <;> simp [hh]
  unfold splitCount
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hbox := box_sum (fun f => (good H f ∧ outer f = S) ∧ middle H S f = I)
    (allowed H S I) (w4 d v a l) (allowed_iff H S I hI)
  refine Eq.trans ?_ (hbox.trans ?_)
  · refine Finset.sum_congr rfl fun f _ => ?_
    by_cases he : (good H f ∧ outer f = S) ∧ middle H S f = I <;> simp [w,he]
  simp_rw [local_sum]
  have h1 : active H S ⊆ S := filter_subset _ _
  have h2 : lifted H S I ⊆ active H S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact j.property
  rw [prod_split _ _ (subset_univ S),prod_split _ _ h1,prod_split _ _ h2]
  simp only [coeff, lifted, card_map, card_univ, Fintype.card_fin, Fintype.card_coe,
     prod_const]
  ring


/-- The two extreme four-colour hosts dominate every interior parameter choice. -/
theorem four_boundary (d v a l : ℝ) (hd : 0 ≤ d) (hv : 0 < v) (ha : 0 ≤ a) (hl : 0 ≤ l) :
    let u := v+a+l
    let R := v^2+2*a*v
    let t := u-Real.sqrt (u^2-R)
    0 < t ∧ t ≤ v ∧ Real.sqrt R ≤ u ∧ t^2+2*(u-t)*t = R ∧
      four H d v a l ≤ max (four H d (Real.sqrt R) 0 (u-Real.sqrt R)) (four H d t (u-t) 0) := by
  intro u R t
  have hu : 0 ≤ u := by unfold u; positivity
  have h := split_endpoints (univ : Finset (Finset (Fin n))) (fun S => ↥(active H S))
    (fun S => core H S) (coeff H d u) (fun S _ => by unfold coeff; positivity)
    ha hv (show a+v ≤ u by unfold u; linarith)
  rw [four_expand,four_expand,four_expand, show Real.sqrt R+0+(u-Real.sqrt R)=u by ring,
      show t+(u-t)+0=u by ring]
  exact h

/-- Identifying colours with identical neighbourhoods on the positive support. -/
theorem collapse {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (R : A → A → Prop) (Q : B → B → Prop) (w : A → ℝ) (W : B → ℝ) (p : A → B)
    (hw : ∀ j, W j = ∑ i, if p i = j then w i else 0)
    (hr : ∀ i j, w i ≠ 0 → w j ≠ 0 → (R i j ↔ Q (p i) (p j))) :
    countW H R w = countW H Q W := by
  let P (g : Fin n → B) := ∀ i j, H.Adj i j → Q (g i) (g j)
  let z (f : Fin n → A) := ∏ i, w (f i)
  have hW (g : Fin n → B) : (∏ i, W (g i)) =
      ∑ f : Fin n → A, if p ∘ f = g then z f else 0 := by
    have e := box_sum (fun f : Fin n → A => p ∘ f = g) (fun i j => p j = g i) w
      (fun f => ⟨fun he i => congrFun he i, fun he => funext he⟩)
    simp_rw [hw]
    refine Eq.trans ?_ (e.symm.trans ?_)
    · refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : p j = g i <;> simp [h]
    · refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : p ∘ f = g <;> simp [h,z]
  unfold countW
  have ite_sum (p : Prop) [Decidable p] (v : (Fin n → A) → ℝ) :
      (if p then ∑ f, v f else 0) = ∑ f, if p then v f else 0 := by
    rw [Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp_rw [hW, ite_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have au (g : Fin n → B) : (if P g then (if p ∘ f = g then z f else 0) else 0) =
      if p ∘ f = g then (if P g then z f else 0) else 0 := by
    by_cases hg : P g <;> simp [hg]
  change _ = ∑ g, if P g then (if p ∘ f = g then z f else 0) else 0
  simp_rw [au]
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
  by_cases h : ∀ i, w (f i) ≠ 0
  · have e : (∀ i j, H.Adj i j → R (f i) (f j)) ↔ P (p ∘ f) := by
      unfold P
      simp only [Function.comp_apply,hr _ _ (h _) (h _)]
    by_cases hc : P (p ∘ f) <;> simp [e,hc,z]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hz := Finset.prod_eq_zero (f := fun j => w (f j)) (mem_univ i) hi
    simp [z,hz]

open ThreeClass

/-- Any mass-preserving map into the three colours gives an official candidate. -/
theorem parameterized_collapse (d v a l x y b : ℝ) (p : Fin 4 → Fin 3)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) (hb : b = 2*x-x^2+y^2)
    (hw : ∀ j : Fin 3, ![x,y,1-x-y] j = ∑ i, if p i = j then w4 d v a l i else 0)
    (hr : ∀ i j : Fin 4, w4 d v a l i ≠ 0 → w4 d v a l j ≠ 0 →
      (i.val + j.val ≤ 3 ↔ (p i).val + (p j).val ≤ 2)) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, four H d v a l = val3 H b q := by
  subst b
  obtain ⟨q,hq,he,hf,hg⟩ := parameterize hx hy hs
  refine ⟨q,hq,?_⟩
  rw [three_host]
  apply collapse H _ _ _ _ p _ hr
  intro j
  rw [← hw]
  fin_cases j <;> simp [colourWeight,he,hf,hg]

/-- The four-colour inequality, including degenerate and empty classes. -/
theorem four_le (d v a l : ℝ) (hd : 0 ≤ d) (hv : 0 ≤ v) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hs : d+v+a+l = 1) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, four H d v a l ≤ val3 H (2*d-d^2+(v^2+2*a*v)) q := by
  rcases hv.eq_or_lt with h | h
  · subst v
    obtain ⟨q,hq,he⟩ := parameterized_collapse H d 0 a l d 0 (2*d-d^2+(0^2+2*a*0))
      ![0,2,2,2] hd le_rfl (by linarith) (by ring)
      (by intro j; fin_cases j <;> norm_num [w4,Fin.sum_univ_succ]; linarith)
      (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [w4])
    exact ⟨q,hq,he.le⟩
  let u := v+a+l
  let R := v^2+2*a*v
  let t := u-Real.sqrt (u^2-R)
  have hu : d+u=1 := by unfold u; linarith
  have hr : 0 ≤ R := by unfold R; positivity
  obtain ⟨ht,htv,hrle,htR,hb⟩ := four_boundary H d v a l hd h ha hl
  rcases le_max_iff.mp hb with h1 | h2
  · obtain ⟨q,hq,he⟩ := parameterized_collapse H d (Real.sqrt R) 0 (u-Real.sqrt R)
      d (Real.sqrt R) (2*d-d^2+R) ![0,1,2,2] hd (Real.sqrt_nonneg R)
      (by change Real.sqrt R ≤ u at hrle; linarith) (by rw [Real.sq_sqrt hr])
      (by intro j; fin_cases j <;> norm_num [w4,Fin.sum_univ_succ]; linarith)
      (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [w4])
    exact ⟨q,hq,h1.trans_eq he⟩
  · have hut : t ≤ u := sub_le_self _ (Real.sqrt_nonneg _)
    change t^2+2*(u-t)*t = R at htR
    obtain ⟨q,hq,he⟩ := parameterized_collapse H d t (u-t) 0 (d+t) 0 (2*d-d^2+R)
      ![0,0,2,2] (add_nonneg hd ht.le) le_rfl (by linarith)
      (by rw [← htR,show u=1-d by linarith]; ring)
      (by intro j; fin_cases j <;> norm_num [w4,Fin.sum_univ_succ]; linarith)
      (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [w4])
    exact ⟨q,hq,h2.trans_eq he⟩

/-- Counting K₂ gives exactly the scalar constraint used in four_le. -/
theorem four_edges (d v a l : ℝ) (hs : d+v+a+l = 1) :
    four (⊤ : SimpleGraph (Fin 2)) d v a l = 2*d-d^2+(v^2+2*a*v) := by
  let e : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun c => (c 0,c 1)
      invFun := fun p => ![p.1,p.2]
      left_inv := by intro c; funext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl }
  let w := w4 d v a l
  let h := fun p : Fin 4 × Fin 4 => if p.1.val + p.2.val ≤ 3 then w p.1 * w p.2 else 0
  have h1 : four (⊤ : SimpleGraph (Fin 2)) d v a l = ∑ p, h p := by
    unfold four countW
    refine Fintype.sum_equiv e _ h fun c => ?_
    change _ = h (c 0,c 1)
    simp [Fin.forall_fin_two, Fin.prod_univ_two, h, w, add_comm (c 1).val (c 0).val]
  rw [h1,Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ,h,w,w4]
  linear_combination 2*d*hs

/-- A finite four-class reformulation of the target. -/
def FourUpper : Prop :=
  ∀ (k : ℕ) (F : SimpleGraph (Fin k)) (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m →
    ∃ d v a l : ℝ, 0 ≤ d ∧ 0 ≤ v ∧ 0 ≤ a ∧ 0 ≤ l ∧ d+v+a+l = 1 ∧
      edges G = four (⊤ : SimpleGraph (Fin 2)) d v a l ∧ density F G ≤ four F d v a l

theorem sufficient (hu : FourUpper) : ExtremalIdentity := by
  apply finite_iff.mp
  intro k F m G hm
  obtain ⟨d,v,a,l,hd,hv,ha,hl,hs,he,hf⟩ := hu k F m G hm
  rw [he,four_edges d v a l hs]
  obtain ⟨q,hq,h⟩ := four_le F d v a l hd hv ha hl hs
  exact ⟨q,hq,hf.trans h⟩

theorem four_iff : FourUpper ↔ ExtremalIdentity := by
  refine ⟨sufficient,?_⟩
  intro hu k F m G hm
  obtain ⟨q,hq,h⟩ := finite_iff.mpr hu k F m G hm
  have hb : edges G ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by unfold edges; positivity, ?_⟩
    rw [← edge_hom]
    exact density_le_one _ G hm
  generalize he : edges G = b at hb h ⊢
  obtain ⟨hv,hd,hl,hs⟩ := weights_valid b q hb hq
  have eq (r : ℕ) (J : SimpleGraph (Fin r)) :
      four J (rW b q) (yW b q) 0 (bW b q) = val3 J b q := by
    rw [three_host]
    apply collapse J _ _ _ _ ![0,1,2,2]
    · intro j; fin_cases j <;> norm_num [colourWeight,w4,Fin.sum_univ_succ]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [w4]
  refine ⟨_,_,_,_,hd,hv,le_rfl,hl,by linarith,?_,?_⟩
  · rw [eq,edge_value b q hb hq]
  · rw [eq]; exact h

/- Induction on the number of layers. We optimize arbitrary nonnegative
   linear combinations, with isolated vertices retained in the source graphs. -/

abbrev Row (k : ℕ) := SimpleGraph (Fin k) → ℝ

def tri (d v l : ℝ) : Row n := fun F =>
  countW F (fun i j : Fin 3 => i.val+j.val ≤ 2) (![d,v,l] : Fin 3 → ℝ)

def ext4 (d v a l : ℝ) : Row n := fun F =>
  countW F (fun i j : Fin 4 => i.val+j.val ≤ 2) (w4 d v a l)

variable {ι : Type} [Fintype ι] (F : ι → SimpleGraph (Fin n)) (c : ι → ℝ)

def objective (f : Row n) := ∑ i, c i * f (F i)

def Fits (b : ℝ) (f : Row n) : Prop :=
  ∃ d v l : ℝ, 0 ≤ d ∧ 0 ≤ v ∧ 0 ≤ l ∧ d+v+l=1 ∧ b=2*d-d^2+v^2 ∧
    objective F c f ≤ objective F c (tri d v l)

theorem mix_boundary (hc : ∀ i, 0 ≤ c i) (d v a l : ℝ)
    (hd : 0 ≤ d) (hv : 0 < v) (ha : 0 ≤ a) (hl : 0 ≤ l) :
    let u := v+a+l
    let R := v^2+2*a*v
    let t := u-Real.sqrt (u^2-R)
    let B := fun x y z => objective F c (fun J => four J d x y z)
    0 < t ∧ t ≤ v ∧ Real.sqrt R ≤ u ∧ t^2+2*(u-t)*t = R ∧
      B v a l ≤ max (B (Real.sqrt R) 0 (u-Real.sqrt R)) (B t (u-t) 0) := by
  intro u R t B
  have hu : 0 ≤ u := by unfold u; positivity
  let C (p : ι × Finset (Fin n)) := c p.1 * coeff (F p.1) d u p.2
  have h := split_endpoints (univ : Finset (ι × Finset (Fin n)))
    (fun p => ↥(active (F p.1) p.2)) (fun p => core (F p.1) p.2) C
    (fun p _ => mul_nonneg (hc _) (by unfold coeff; positivity))
    ha hv (show a+v ≤ u by unfold u; linarith)
  have e (x y z : ℝ) (he : x+y+z=u) : B x y z =
      ∑ p : ι × Finset (Fin n), C p * splitCount (core (F p.1) p.2) y x := by
    rw [Fintype.sum_prod_type]
    simp only [B,objective,four_expand,he,Finset.mul_sum,C,mul_assoc]
  rw [e v a l rfl,e _ 0 _ (by ring),e t _ _ (by ring)]
  exact h

theorem mix_four (hc : ∀ i, 0 ≤ c i) (d v a l : ℝ) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hl : 0 ≤ l) (hs : d+v+a+l=1) :
    Fits F c (2*d-d^2+(v^2+2*a*v)) (fun J => four J d v a l) := by
  rcases hv.eq_or_lt with h | h
  · subst v
    refine ⟨d,0,a+l,hd,le_rfl,add_nonneg ha hl,by linarith,by ring,le_of_eq ?_⟩
    refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
    apply collapse (F i) _ _ _ _ ![0,2,2,2]
    · intro j; fin_cases j <;> norm_num [w4,Fin.sum_univ_succ]
    · intro j k; fin_cases j <;> fin_cases k <;> norm_num [w4]
  let u := v+a+l
  let R := v^2+2*a*v
  let t := u-Real.sqrt (u^2-R)
  have hu : d+u=1 := by unfold u; linarith
  have hr : 0 ≤ R := by unfold R; positivity
  obtain ⟨ht,_,hrle,htR,hb⟩ := mix_boundary F c hc d v a l hd h ha hl
  rcases le_max_iff.mp hb with h1 | h2
  · refine ⟨d,Real.sqrt R,u-Real.sqrt R,hd,Real.sqrt_nonneg _,sub_nonneg.mpr hrle,
      by linarith,by rw [Real.sq_sqrt hr],h1.trans_eq ?_⟩
    refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
    apply collapse (F i) _ _ _ _ ![0,1,2,2]
    · intro j; fin_cases j <;> norm_num [w4,Fin.sum_univ_succ,R,u]
    · intro j k; fin_cases j <;> fin_cases k <;> norm_num [w4]
  · have hut : t ≤ u := sub_le_self _ (Real.sqrt_nonneg _)
    change t^2+2*(u-t)*t = R at htR
    refine ⟨d+t,0,u-t,add_nonneg hd ht.le,le_rfl,sub_nonneg.mpr hut,by linarith,
      ?_,h2.trans_eq ?_⟩
    · change 2*d-d^2+R=_
      rw [← htR,show u=1-d by linarith]; ring
    refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
    apply collapse (F i) _ _ _ _ ![0,0,2,2]
    · intro j; fin_cases j <;> norm_num [w4,Fin.sum_univ_succ,t,R,u]
    · intro j k; fin_cases j <;> fin_cases k <;> norm_num [w4]

def side (j : Fin 4) : Bool := decide (2 ≤ j.val)

def okSide (g : Fin n → Bool) := ∀ i j, H.Adj i j → g i = false ∨ g j = false

def crossing (g : Fin n → Bool) (i : Fin n) := ∃ j, H.Adj i j ∧ g i ≠ g j

def pick (g : Fin n → Bool) (i : Fin n) (b : Fin 4) :=
  side b = g i ∧ (crossing H g i → b.val % 2 = 0)

theorem sides_ok (f : Fin n → Fin 4) (h : ∀ i j, H.Adj i j → (f i).val+(f j).val ≤ 2) :
    okSide H (side ∘ f) := by
  intro i j hij
  have he := h i j hij
  simp only [Function.comp_apply,side,decide_eq_false_iff_not]
  omega

theorem pick_iff (g : Fin n → Bool) (hg : okSide H g) (f : Fin n → Fin 4) :
    ((∀ i j, H.Adj i j → (f i).val+(f j).val ≤ 2) ∧ side ∘ f = g) ↔
      ∀ i, pick H g i (f i) := by
  constructor
  · rintro ⟨h,rfl⟩ i
    refine ⟨rfl,?_⟩
    rintro ⟨j,hj,he⟩
    have hh := h i j hj
    simp only [Function.comp_apply,side,ne_eq,decide_eq_decide] at he
    omega
  · intro h
    refine ⟨?_,funext fun i => (h i).1⟩
    intro i j hij
    have e := hg i j hij
    have hi := (h i).1
    have hj := (h j).1
    by_cases hc : g i = g j
    · rw [← hi,← hj] at e hc
      simp only [side,decide_eq_false_iff_not,decide_eq_decide] at e hc
      omega
    · have h1 := (h i).2 ⟨j,hij,hc⟩
      have h2 := (h j).2 ⟨i,hij.symm,Ne.symm hc⟩
      rw [← hi,← hj] at e
      simp only [side,decide_eq_false_iff_not] at e
      omega

def touched (g : Fin n → Bool) (b : Bool) :=
  univ.filter fun i => g i = b ∧ crossing H g i

def freeWeight (g : Fin n → Bool) (D A : ℝ) :=
  ∏ i, if crossing H g i then 1 else if g i then A else D

theorem pick_weight (g : Fin n → Bool) (d v a l : ℝ) (i : Fin n) :
    (∑ j : Fin 4, if pick H g i j then w4 d v a l j else 0) =
    (if crossing H g i then 1 else if g i then a+l else d+v) *
    (if i ∈ touched H g false then d else 1) * (if i ∈ touched H g true then a else 1) := by
  cases hg : g i <;> by_cases ht : crossing H g i <;>
    norm_num [pick,w4,Fin.sum_univ_succ,touched,hg,ht,side]

theorem ext_expand (d v a l : ℝ) : ext4 d v a l H =
    ∑ g ∈ univ.filter (okSide H), freeWeight H g (d+v) (a+l) *
       d^(touched H g false).card * a^(touched H g true).card := by
  let P (f : Fin n → Fin 4) := ∀ i j, H.Adj i j → (f i).val+(f j).val ≤ 2
  let w (f : Fin n → Fin 4) := ∏ i, w4 d v a l (f i)
  have e := group_sum (univ.filter (okSide H)) P (fun f => side ∘ f) w
    (fun f hf => mem_filter.mpr ⟨mem_univ _,sides_ok H f hf⟩)
  refine Eq.trans ?_ (e.trans ?_)
  · refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hh : P f
    · rw [ite_eq_left hh]; symm; exact ite_eq_left hh
    · rw [ite_eq_right hh]; symm; exact ite_eq_right hh
  refine Finset.sum_congr rfl fun g hg => ?_
  have eb := box_sum (fun f => P f ∧ side ∘ f = g) (pick H g) (w4 d v a l)
    (pick_iff H g (mem_filter.mp hg).2)
  refine Eq.trans ?_ (eb.trans ?_)
  · refine Finset.sum_congr rfl fun f _ => ?_
    by_cases he : P f ∧ side ∘ f = g <;> simp [w,he]
  simp_rw [pick_weight]
  simp only [Finset.prod_mul_distrib,freeWeight,Finset.prod_ite_mem,prod_const,univ_inter]

theorem mix_corner (hc : ∀ i, 0 ≤ c i) (d v a l : ℝ) (hd : 0 < d) (hv : 0 ≤ v)
    (ha : 0 < a) (hl : 0 ≤ l) :
    let D := d+v
    let A := a+l
    let y := d*a/A
    let z := d*a/D
    objective F c (ext4 d v a l) ≤ max (objective F c (ext4 y (D-y) A 0))
      (objective F c (ext4 D 0 z (A-z))) := by
  intro D A y z
  let s := (univ : Finset (ι × (Fin n → Bool))).filter fun p => okSide (F p.1) p.2
  let C (p : ι × (Fin n → Bool)) := c p.1 * freeWeight (F p.1) p.2 D A
  let I (b : Bool) (p : ι × (Fin n → Bool)) := (touched (F p.1) p.2 b).card
  have hC (p) (_ : p ∈ s) : 0 ≤ C p := by
    refine mul_nonneg (hc _) (Finset.prod_nonneg fun i _ => ?_)
    unfold D A
    split_ifs <;> positivity
  have h := corner s C (I false) (I true) hC hd ha
    (show d ≤ D by unfold D; linarith) (show a ≤ A by unfold A; linarith)
  have e (p q r t : ℝ) (hp : p+q=D) (hr : r+t=A) :
      objective F c (ext4 p q r t) = ∑ j ∈ s, C j * p^(I false j) * r^(I true j) := by
    unfold objective s
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ext_expand, hp,hr, ← Finset.sum_filter,Finset.mul_sum]
    simp only [C,I,mul_assoc]
  rw [e d v a l rfl rfl,e y _ A _ (by ring) (by ring),e D _ z _ (by ring) (by ring)]
  exact h

/-- Attach an isolated class to a three-class host and compress again. -/
theorem mix_ext (hc : ∀ i, 0 ≤ c i) (d v a l : ℝ) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hl : 0 ≤ l) (hs : d+v+a+l=1) :
    Fits F c ((d+v)^2+2*d*a) (ext4 d v a l) := by
  rcases hd.eq_or_lt with h | h
  · subst d
    refine ⟨0,v,a+l,le_rfl,hv,add_nonneg ha hl,by linarith,by ring,le_of_eq ?_⟩
    refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
    apply collapse (F i) _ _ _ _ ![0,1,2,2]
    · intro j; fin_cases j <;> norm_num [w4,Fin.sum_univ_succ]
    · intro j k; fin_cases j <;> fin_cases k <;> norm_num [w4]
  rcases ha.eq_or_lt with h' | h'
  · subst a
    refine ⟨0,d+v,l,le_rfl,add_nonneg hd hv,hl,by linarith,by ring,le_of_eq ?_⟩
    refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
    apply collapse (F i) _ _ _ _ ![1,1,2,2]
    · intro j; fin_cases j <;> norm_num [w4,Fin.sum_univ_succ]
    · intro j k; fin_cases j <;> fin_cases k <;> norm_num [w4]
  let D := d+v
  let A := a+l
  let y := d*a/A
  let z := d*a/D
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < A := by unfold A; positivity
  have hT : D+A=1 := by unfold D A; linarith
  have hy : y ≤ D := by
    apply (div_le_iff₀ hA).mpr
    unfold D A; nlinarith
  have hz : z ≤ A := by
    apply (div_le_iff₀ hD).mpr
    unfold D A; nlinarith
  rcases le_max_iff.mp (mix_corner F c hc d v a l h hv h' hl) with h1 | h2
  · refine ⟨y,D-y,A,by unfold y; positivity,sub_nonneg.mpr hy,hA.le,by linarith,?_,h1.trans_eq ?_⟩
    · have he : y*A=d*a := div_mul_cancel₀ _ hA.ne'
      change D^2+2*d*a=_
      rw [show A=1-D by linarith] at he
      nlinarith
    · refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
      apply collapse (F i) _ _ _ _ ![0,1,2,2]
      · intro j; fin_cases j <;> norm_num [w4,Fin.sum_univ_succ,D,A,y]
      · intro j k; fin_cases j <;> fin_cases k <;> norm_num [w4]
  · have he : z*D=d*a := div_mul_cancel₀ _ hD.ne'
    obtain ⟨r,s,t,hr,hs',ht,hst,hb,hm⟩ := mix_four F c hc 0 D z (A-z) le_rfl hD.le
      (by unfold z; positivity) (sub_nonneg.mpr hz) (by linarith)
    refine ⟨r,s,t,hr,hs',ht,hst,?_,h2.trans (le_trans (le_of_eq ?_) hm)⟩
    · change D^2+2*d*a=_
      nlinarith
    · refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
      apply collapse (F i) _ _ _ _ ![1,1,2,3]
      · intro j; fin_cases j <;> norm_num [w4,Fin.sum_univ_succ,D,A,z]
      · intro j k; fin_cases j <;> fin_cases k <;> norm_num [w4]

/-- A new layer is either a universal clique or an isolated independent set.
    A true flag in g indicates a vertex sent to that layer. -/
def keepOld (g : Fin n → Bool) : SimpleGraph (Fin n) where
  Adj i j := H.Adj i j ∧ g i = false ∧ g j = false
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

def permitted (b : Bool) (g : Fin n → Bool) :=
  ∀ i j, H.Adj i j → (g i = false ∧ g j = false) ∨ b = true

def layerCoeff (b : Bool) (x : ℝ) (g : Fin n → Bool) : ℝ :=
  if permitted H b g then ∏ i, if g i then x else 1-x else 0

def attachLayer (b : Bool) (x : ℝ) (f : Row n) : Row n := fun J =>
  ∑ g : Fin n → Bool, layerCoeff J b x g * f (keepOld J g)

def liftedRel {A : Type} (R : A → A → Prop) (b : Bool) (i j : Bool × A) :=
  if i.1 = false ∧ j.1 = false then R i.2 j.2 else b = true

def liftedWeight {A : Type} (w : A → ℝ) (x : ℝ) (i : Bool × A) :=
  (if i.1 then x else 1-x) * w i.2

theorem attach_count {A : Type} [Fintype A] (R : A → A → Prop) (w : A → ℝ)
    (b : Bool) (x : ℝ) :
    attachLayer b x (fun J => countW J R w) H =
      countW H (liftedRel R b) (liftedWeight w x) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => A)
  let val (p : (Fin n → Bool) × (Fin n → A)) := layerCoeff H b x p.1 *
    (if ∀ i j, (keepOld H p.1).Adj i j → R (p.2 i) (p.2 j) then ∏ i, w (p.2 i) else 0)
  have eq : attachLayer b x (fun J => countW J R w) H = ∑ p, val p := by
    rw [Fintype.sum_prod_type]
    simp only [val,attachLayer,countW,Finset.mul_sum]
  rw [eq]
  symm
  refine Fintype.sum_equiv e _ val fun f => ?_
  let g := fun i => (f i).1
  let k := fun i => (f i).2
  have h : (∀ i j, H.Adj i j → liftedRel R b (f i) (f j)) ↔
      permitted H b g ∧ (∀ i j, (keepOld H g).Adj i j → R (k i) (k j)) := by
    constructor
    · intro h
      constructor
      · intro i j hij
        by_cases hc : g i = false ∧ g j = false
        · exact Or.inl hc
        · have he := h i j hij
          unfold liftedRel at he
          change ¬ ((f i).1 = false ∧ (f j).1 = false) at hc
          rw [ite_eq_right hc] at he
          exact Or.inr he
      · intro i j hij
        have he := h i j hij.1
        unfold liftedRel at he
        have ha : (f i).1 = false ∧ (f j).1 = false := hij.2
        rw [ite_eq_left ha] at he
        exact he
    · rintro ⟨h1,h2⟩ i j hij
      unfold liftedRel
      split_ifs with he
      · exact h2 i j ⟨hij,he⟩
      · exact (h1 i j hij).resolve_left he
  change _ = val (g,k)
  by_cases hp : permitted H b g
  · by_cases hw : ∀ i j, (keepOld H g).Adj i j → R (k i) (k j)
    · simp only [h,val,layerCoeff,hp,true_and,ite_true,liftedWeight,Finset.prod_mul_distrib]
      rw [ite_eq_left hw, ite_eq_left hw]
    · simp [h,val,layerCoeff,hp,hw]
  · simp [h,val,layerCoeff,hp]

theorem attach_false (d v l x : ℝ) (hs : d+v+l=1) :
    attachLayer false x (tri d v l) H = ext4 ((1-x)*d) ((1-x)*v) ((1-x)*l) x H := by
  unfold tri
  rw [attach_count]
  let p (j : Bool × Fin 3) : Fin 4 := if j.1 then 3 else ![0,1,2] j.2
  apply collapse H _ _ _ _ p
  · intro j
    fin_cases j <;> norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,p,
      w4,liftedWeight]; nlinarith [congrArg (x * ·) hs]
  · rintro ⟨b,i⟩ ⟨b',j⟩
    cases b <;> cases b' <;> fin_cases i <;> fin_cases j <;> norm_num [p,liftedRel]

theorem attach_true (d v l x : ℝ) (hs : d+v+l=1) :
    attachLayer true x (tri d v l) H = tri (x+(1-x)*d) ((1-x)*v) ((1-x)*l) H := by
  unfold tri
  rw [attach_count]
  let p (j : Bool × Fin 3) : Fin 3 := if j.1 then 0 else j.2
  apply collapse H _ _ _ _ p
  · intro j
    fin_cases j <;> norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,p,
      liftedWeight]; nlinarith [congrArg (x * ·) hs]
  · rintro ⟨b,i⟩ ⟨b',j⟩
    cases b <;> cases b' <;> fin_cases i <;> fin_cases j <;> norm_num [p,liftedRel]

def newEdge (b : Bool) (x e : ℝ) : ℝ :=
  (1-x)^2*e + if b then 2*x-x^2 else 0

/-- A finite weighted threshold construction from a three-class seed.
    A singleton clique or independent class is permitted as a degenerate seed.
    At each step, x is the fraction assigned to the new layer. -/
inductive Built : {A : Type} → (A → A → Prop) → (A → ℝ) → ℝ → Prop where
  | seed (d v l : ℝ) (hd : 0 ≤ d) (hv : 0 ≤ v) (hl : 0 ≤ l) (hs : d+v+l=1) :
    Built (fun i j : Fin 3 => i.val+j.val ≤ 2) ![d,v,l] (2*d-d^2+v^2)
  | step {A : Type} {R : A → A → Prop} {w : A → ℝ} {e : ℝ} (h : Built R w e)
      (b : Bool) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Built (liftedRel R b) (liftedWeight w x) (newEdge b x e)

def CanFit (n : ℕ) (e : ℝ) (f : Row n) : Prop :=
  ∀ (τ : Type) [Fintype τ] (J : τ → SimpleGraph (Fin n)) (a : τ → ℝ),
    (∀ j, 0 ≤ a j) → Fits J a e f

theorem fit_step {e : ℝ} {f : Row n} (ih : CanFit n e f) (b : Bool) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) : CanFit n (newEdge b x e) (attachLayer b x f) := by
  intro τ inst J a ha
  let L (p : τ × (Fin n → Bool)) := keepOld (J p.1) p.2
  let C (p : τ × (Fin n → Bool)) := a p.1 * layerCoeff (J p.1) b x p.2
  have hx0 := hx.1
  have hx1 := sub_nonneg.mpr hx.2
  have hC (p) : 0 ≤ C p := by
    refine mul_nonneg (ha _) ?_
    unfold layerCoeff
    split
    · apply Finset.prod_nonneg
      intro i _
      split <;> assumption
    · exact le_rfl
  have hobj (r : Row n) : objective J a (attachLayer b x r) = objective L C r := by
    unfold objective
    rw [Fintype.sum_prod_type]
    simp only [L,C,attachLayer,Finset.mul_sum,mul_assoc]
  obtain ⟨d,v,l,hd,hv,hl,hs,hb,h⟩ := ih _ L C hC
  rw [← hobj,← hobj] at h
  subst e
  have hD := mul_nonneg hx1 hd
  have hV := mul_nonneg hx1 hv
  have hL := mul_nonneg hx1 hl
  have he : (1-x)*d+(1-x)*v+(1-x)*l+x=1 := by linear_combination (1-x)*hs
  cases b
  · rw [show attachLayer false x (tri d v l : Row n) = _ from funext fun K =>
          attach_false K d v l x hs] at h
    obtain ⟨p,q,r,hp,hq,hr,hu,he',ht⟩ := mix_ext J a ha _ _ _ _ hD hV hL hx0 he
    refine ⟨p,q,r,hp,hq,hr,hu,?_,h.trans ht⟩
    rw [← he']
    simp only [newEdge,Bool.false_eq_true,ite_false]
    rw [show l=1-d-v by linarith]; ring
  · rw [show attachLayer true x (tri d v l : Row n) = _ from funext fun K =>
          attach_true K d v l x hs] at h
    refine ⟨_,_,_,add_nonneg hx0 hD,hV,hL,by linarith,?_,h⟩
    simp only [newEdge,ite_true]; ring

theorem fit_built {A : Type} [ft : Fintype A] {R : A → A → Prop} {w : A → ℝ} {e : ℝ}
    (h : Built R w e) (k : ℕ) : CanFit k e (fun J => countW J R w) := by
  revert ft
  induction h with
  | seed d v l hd hv hl hs =>
    let base := (inferInstance : Fintype (Fin 3))
    intro ft
    have eq : ft = base := Subsingleton.elim _ _
    subst ft
    intro τ _ J a _
    exact ⟨d,v,l,hd,hv,hl,hs,rfl,le_rfl⟩
  | @step A R w e h b x hx ih =>
    intro ft
    have : Fintype A := Fintype.ofInjective (fun a : A => (false,a))
      (fun _ _ h => congrArg Prod.snd h)
    have eq : ft = instFintypeProd Bool A := Subsingleton.elim _ _
    subst ft
    have ht := fit_step (@ih this) b x hx
    simp_rw [show attachLayer b x (fun J : SimpleGraph (Fin k) => countW J R w) = _ from
      funext fun J => attach_count J R w b x] at ht
    exact ht

theorem threshold_le {A : Type} [Fintype A] {R : A → A → Prop} {w : A → ℝ} {e : ℝ}
    (h : Built R w e) : ∃ q ∈ Set.Icc (0:ℝ) 1, countW H R w ≤ val3 H e q := by
  obtain ⟨d,v,l,hd,hv,hl,hs,hb,hv'⟩ :=
    fit_built h n Unit (fun _ => H) (fun _ => 1) (fun _ => zero_le_one)
  simp only [objective,Fintype.sum_unique,one_mul] at hv'
  subst e
  obtain ⟨q,hq,he,hf,hg⟩ := parameterize hd hv (by linarith)
  refine ⟨q,hq,hv'.trans_eq ?_⟩
  rw [three_host]
  unfold tri
  congr 1
  funext j
  fin_cases j <;> simp [colourWeight,he,hf,hg]
  linarith

abbrev Ktwo : SimpleGraph (Fin 2) := ⊤

theorem count_edge {A : Type} [Fintype A] (R : A → A → Prop) (w : A → ℝ)
    (hs : ∀ i j, R i j → R j i) :
    countW Ktwo R w = ∑ i, ∑ j, if R i j then w i * w j else 0 := by
  let e : (Fin 2 → A) ≃ A × A :=
    { toFun := fun c => (c 0,c 1)
      invFun := fun p => ![p.1,p.2]
      left_inv := by intro c; funext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl }
  let f (p : A × A) := if R p.1 p.2 then w p.1 * w p.2 else 0
  have he : countW Ktwo R w = ∑ p, f p := by
    refine Fintype.sum_equiv e _ f fun g => ?_
    change _ = f (g 0,g 1)
    by_cases h : R (g 0) (g 1)
    · simp [Ktwo,Fin.forall_fin_two,Fin.prod_univ_two,f,h,hs _ _ h]
    · simp [Ktwo,Fin.forall_fin_two,f,h]
  rw [he,Fintype.sum_prod_type]

theorem lifted_edge {A : Type} [Fintype A] (R : A → A → Prop) (w : A → ℝ)
    (hw : ∑ i, w i = 1) (b : Bool) (x : ℝ) :
    (∑ i, ∑ j, if liftedRel R b i j then liftedWeight w x i * liftedWeight w x j else 0) =
      newEdge b x (∑ i, ∑ j, if R i j then w i * w j else 0) := by
  have aux (i j : A) : (if R i j then (1-x)*w i*((1-x)*w j) else 0) =
      (1-x)^2 * (if R i j then w i * w j else 0) := by split <;> ring
  cases b <;> simp only [Fintype.sum_prod_type,Fintype.sum_bool,liftedWeight,liftedRel,
    Bool.true_eq_false,Bool.false_eq_true,false_and,and_false,true_and,ite_false,ite_true,
    aux,← Finset.mul_sum,hw,mul_one,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const_zero,newEdge] <;> ring

/-- The edge coordinate is the actual K₂ density and all weights are probabilities. -/
theorem built_valid {A : Type} [ft : Fintype A] {R : A → A → Prop} {w : A → ℝ} {e : ℝ}
    (h : Built R w e) : (∀ i j, R i j → R j i) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        countW Ktwo R w = e := by
  revert ft
  induction h with
  | seed d v l hd hv hl hs =>
    let base := (inferInstance : Fintype (Fin 3))
    intro ft
    have eq : ft = base := Subsingleton.elim _ _
    subst ft
    have hr (i j : Fin 3) (h : i.val+j.val ≤ 2) : j.val+i.val ≤ 2 := by omega
    refine ⟨hr,?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [hd,hv,hl]
    · simp [base,Fin.sum_univ_succ,← add_assoc,hs]
    · rw [count_edge _ _ hr]
      norm_num [base,Fin.sum_univ_succ]
      linear_combination 2*d*hs
  | @step A R w e h b x hx ih =>
    intro ft
    have : Fintype A := Fintype.ofInjective (fun a : A => (false,a))
      (fun _ _ h => congrArg Prod.snd h)
    have eq : ft = instFintypeProd Bool A := Subsingleton.elim _ _
    subst ft
    obtain ⟨hr,hn,hw,he⟩ := @ih this
    have hr' (i j : Bool × A) (h : liftedRel R b i j) : liftedRel R b j i := by
      obtain ⟨u,i⟩ := i
      obtain ⟨v,j⟩ := j
      cases u <;> cases v <;> simp [liftedRel] at h ⊢ <;> first | exact h | exact hr _ _ h
    refine ⟨hr',?_,?_,?_⟩
    · intro i; apply mul_nonneg _ (hn _); split
      · exact hx.1
      · exact sub_nonneg.mpr hx.2
    · simp [Fintype.sum_prod_type,liftedWeight,← Finset.mul_sum,hw]
    · rw [count_edge _ _ hr',lifted_edge R w hw,← count_edge _ _ hr,he]

/-- The approximation statement proved in Shift.approximation. The second coordinate
    is a lower bound, so no maximizer or exact finite density is assumed. -/
def thresholdRegion (J : SimpleGraph (Fin n)) : Set (ℝ × ℝ) :=
  {p | ∃ (A : Type) (_ : Fintype A) (R : A → A → Prop) (w : A → ℝ) (e : ℝ),
    Built R w e ∧ p.1 = countW Ktwo R w ∧ p.2 ≤ countW J R w}

def ThresholdApprox : Prop :=
  ∀ (k : ℕ) (J : SimpleGraph (Fin k)) (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m →
    (edges G, density J G) ∈ closure (thresholdRegion J)

theorem of_threshold_approx (ha : ThresholdApprox) : ExtremalIdentity := by
  apply finite_iff.mp
  intro k J m G hm
  obtain ⟨x,hx,hc⟩ := mem_closure_iff_seq_limit.mp (ha k J m G hm)
  have hn : ∀ i, ∃ q ∈ Set.Icc (0:ℝ) 1, (x i).2 ≤ val3 J (x i).1 q := by
    intro i
    obtain ⟨A,inst,R,w,e,h,he,hd⟩ := hx i
    have hw := (built_valid h).2.2.2
    obtain ⟨q,hq,hv⟩ := threshold_le J h
    rw [he,hw]
    exact ⟨q,hq,hd.trans hv⟩
  choose q hq hd using hn
  obtain ⟨r,hr,φ,hφ,hrφ⟩ := isCompact_Icc.tendsto_subseq hq
  have hp := hc.comp hφ.tendsto_atTop
  have ht := ((val_cont J).tendsto (edges G,r)).comp
    (((continuous_fst.tendsto (edges G,density J G)).comp hp).prodMk_nhds hrφ)
  exact ⟨r,hr,le_of_tendsto_of_tendsto ((continuous_snd.tendsto (edges G,density J G)).comp hp)
    ht (Eventually.of_forall fun i => hd (φ i))⟩

/- Finite threshold reduction, following the local move of Blekherman and Patel,
   arXiv:2002.12117, Section 3. We use a larger exceptional set of maps. -/
namespace Shift
variable {m k : ℕ} (J : SimpleGraph (Fin k)) (K : SimpleGraph (Fin m)) (u v : Fin m)

def moves (z : Fin m) : Prop := z ≠ u ∧ K.Adj v z ∧ ¬ K.Adj u z

def cost := (univ.filter (moves K u v)).card

def flip (z i : Fin m) := if moves K u v z then Equiv.swap u v i else i

theorem no_u : ¬ moves K u v u := fun h => h.1 rfl
theorem no_v : ¬ moves K u v v := fun h => h.2.1.ne rfl

theorem moved_swap (i : Fin m) : moves K u v (Equiv.swap u v i) ↔ moves K u v i := by
  by_cases hi : i=u
  · simp [hi,no_u,no_v]
  by_cases hj : i=v
  · simp [hj,no_u,no_v]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem moved_flip (z i : Fin m) : moves K u v (flip K u v z i) ↔ moves K u v i := by
  unfold flip; split
  · exact moved_swap _ _ _ _
  · rfl

def graph : SimpleGraph (Fin m) where
  Adj i j := K.Adj (flip K u v j i) (flip K u v i j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

def turn (p : Fin m × Fin m) := (flip K u v p.2 p.1,flip K u v p.1 p.2)

theorem back (p : Fin m × Fin m) : turn K u v (turn K u v p) = p := by
  have he (i j : Fin m) : flip K u v (flip K u v i j) (flip K u v j i) = i := by
    unfold flip at *
    by_cases hj : moves K u v j <;> by_cases hi : moves K u v i <;>
      simp [hi,hj,moved_swap]
  simp only [turn,he]

theorem same_edges : edges (graph K u v) = edges K := by
  let e : {p : Fin m × Fin m // (graph K u v).Adj p.1 p.2} ≃
          {p : Fin m × Fin m // K.Adj p.1 p.2} :=
    { toFun := fun p => ⟨turn K u v p.val,p.property⟩
      invFun := fun p => ⟨turn K u v p.val,by
        change K.Adj (turn K u v (turn K u v p.val)).1 (turn K u v (turn K u v p.val)).2
        rw [back]; exact p.property⟩
      left_inv := fun _ => Subtype.ext (back _ _ _ _)
      right_inv := fun _ => Subtype.ext (back _ _ _ _) }
  unfold edges
  rw [Nat.card_congr e]

def hit (f : Fin k → Fin m) (i : Fin k) := ∃ j, J.Adj i j ∧ moves K u v (f j)

def liftMap (f : Fin k → Fin m) (i : Fin k) :=
  if hit J K u v f i then Equiv.swap u v (f i) else f i

theorem undo (f : Fin k → Fin m) : liftMap J K u v (liftMap J K u v f) = f := by
  have he (i) : moves K u v (liftMap J K u v f i) ↔ moves K u v (f i) := by
    unfold liftMap; split
    · exact moved_swap _ _ _ _
    · rfl
  have ht (i) : hit J K u v (liftMap J K u v f) i ↔ hit J K u v f i := by
    simp only [hit,he]
  funext i
  rw [liftMap,ht]
  by_cases hi : hit J K u v f i <;> simp [hi,liftMap]

def bad (f : Fin k → Fin m) := ∃ i j t, f i = u ∧ f j = v ∧ moves K u v (f t)

def hom (f : Fin k → Fin m) := ∀ i j, J.Adj i j → K.Adj (f i) (f j)

theorem transferable (f : Fin k → Fin m) (h : hom J K f) (hb : ¬ bad K u v f) :
    hom J (graph K u v) (liftMap J K u v f) := by
  intro i j hij
  have he (r s : Fin k) (hrs : J.Adj r s) :
      flip K u v (liftMap J K u v f s) (liftMap J K u v f r) = f r ∨
      (flip K u v (liftMap J K u v f s) (liftMap J K u v f r) = u ∧ K.Adj u (f s) ∧ f r = v) := by
    have hm : moves K u v (liftMap J K u v f s) ↔ moves K u v (f s) := by
      unfold liftMap; split
      · exact moved_swap _ _ _ _
      · rfl
    unfold flip
    by_cases hs : moves K u v (f s)
    · have ht : hit J K u v f r := ⟨s,hrs,hs⟩
      left; rw [ite_eq_left (hm.mpr hs),liftMap,ite_eq_left ht,Equiv.swap_apply_self]
    rw [ite_eq_right (mt hm.mp hs),liftMap]
    by_cases ht : hit J K u v f r
    · rw [ite_eq_left ht]
      obtain ⟨t,hrt,hmt⟩ := ht
      have hne : f r ≠ u := fun e => hmt.2.2 (e ▸ h r t hrt)
      by_cases hv : f r = v
      · right
        refine ⟨by rw [hv,Equiv.swap_apply_right],?_,hv⟩
        by_contra hn
        exact hs ⟨fun hu => hb ⟨s,r,t,hu,hv,hmt⟩,hv ▸ h r s hrs,hn⟩
      · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hne hv)
    · left; rw [ite_eq_right ht]
  change K.Adj (flip K u v _ _) (flip K u v _ _)
  rcases he i j hij with hi | ⟨hi,hui,hvi⟩ <;>
    rcases he j i hij.symm with hj | ⟨hj,huj,hvj⟩ <;> rw [hi,hj]
  · exact h i j hij
  · exact huj.symm
  · exact hui
  · exact False.elim ((h i j hij).ne (hvi.trans hvj.symm))

def exceptionBound (k m : ℕ) := if 3 ≤ k then m^(k-3) else 0

theorem fixed_count (huv : u ≠ v) (i j t : Fin k) (z : Fin m) (hz : moves K u v z) :
    Nat.card {f : Fin k → Fin m // f i=u ∧ f j=v ∧ f t=z} ≤ exceptionBound k m := by
  let B := {f : Fin k → Fin m // f i=u ∧ f j=v ∧ f t=z}
  by_cases hn : Nonempty B
  · obtain ⟨f,hf⟩ := hn.some
    have hij : i ≠ j := fun e => huv (hf.1.symm.trans ((congrArg f e).trans hf.2.1))
    have hti : t ≠ i := fun e => hz.1 (hf.2.2.symm.trans ((congrArg f e).trans hf.1))
    have htj : t ≠ j := fun e => hz.2.1.ne ((hf.2.2.symm.trans ((congrArg f e).trans hf.2.1)).symm)
    let S : Finset (Fin k) := {t,i,j}
    have hs : S.card = 3 := by simp [S,hij,hti,htj]
    have hk : 3 ≤ k := by simpa [hs] using card_le_univ S
    let restrict (a : B) : ↥(univ \ S : Finset (Fin k)) → Fin m := fun r => a.val r.val
    have hi : Function.Injective restrict := by
      intro a b hab
      apply Subtype.ext
      funext r
      by_cases hr : r ∈ S
      · simp only [S,mem_insert,mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact a.property.2.2.trans b.property.2.2.symm
        · exact a.property.1.trans b.property.1.symm
        · exact a.property.2.1.trans b.property.2.1.symm
      · exact congrFun hab ⟨r,by simp [hr]⟩
    refine (Nat.card_le_card_of_injective restrict hi).trans_eq ?_
    rw [Nat.card_fun,Nat.card_fin]
    simp [exceptionBound,hk,hs]
  · have : IsEmpty B := not_nonempty_iff.mp hn
    change Nat.card B ≤ _
    simp

theorem bad_bound (huv : u ≠ v) :
    Nat.card {f : Fin k → Fin m // bad K u v f} ≤ k^3 * cost K u v * exceptionBound k m := by
  let B := {f : Fin k → Fin m // bad K u v f}
  choose I J' T hI hJ hT using (fun f : B => f.property)
  let P := Fin k × Fin k × Fin k × {z : Fin m // moves K u v z}
  let E (p : P) := {f : Fin k → Fin m // f p.1=u ∧ f p.2.1=v ∧ f p.2.2.1=p.2.2.2.val}
  let enc (f : B) : Σ p : P, E p :=
    ⟨(I f,J' f,T f,⟨f.val (T f),hT f⟩),⟨f.val,hI f,hJ f,rfl⟩⟩
  have hi : Function.Injective enc := by
    intro a b he
    exact Subtype.ext (congrArg (fun p => p.2.val) he)
  refine (Nat.card_le_card_of_injective enc hi).trans ?_
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (g := fun _ => exceptionBound k m)
    (fun p _ => fixed_count K u v huv p.1 p.2.1 p.2.2.1 p.2.2.2.val p.2.2.2.property)).trans_eq ?_
  simp only [sum_const,card_univ,smul_eq_mul,P,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_subtype,cost]
  ring

theorem local_bound (huv : u ≠ v) : homCount J K ≤ homCount J (graph K u v) +
    k^3 * cost K u v * exceptionBound k m := by
  let A := {f : Fin k → Fin m // hom J K f}
  let B := {f : Fin k → Fin m // hom J (graph K u v) f}
  let C := {f : Fin k → Fin m // bad K u v f}
  let enc (f : A) : B ⊕ C := if h : bad K u v f.val then Sum.inr ⟨f.val,h⟩ else
      Sum.inl ⟨liftMap J K u v f.val,transferable J K u v f.val f.property h⟩
  let dec : B ⊕ C → (Fin k → Fin m) := Sum.elim (fun f => liftMap J K u v f.val) Subtype.val
  have hd (f : A) : dec (enc f) = f.val := by
    unfold enc; split <;> simp [dec,undo]
  have hi : Function.Injective enc := by
    intro a b h
    exact Subtype.ext ((hd a).symm.trans ((congrArg dec h).trans (hd b)))
  refine (Nat.card_le_card_of_injective enc hi).trans ?_
  rw [Nat.card_sum]
  exact Nat.add_le_add_left (bad_bound K u v huv) _

inductive Peels (D : SimpleGraph (Fin m)) : Finset (Fin m) → Prop where
  | empty : Peels D ∅
  | add {s : Finset (Fin m)} (i : Fin m) (b : Bool) (hi : i ∉ s)
      (h : ∀ j ∈ s, D.Adj i j ↔ b = true) (ht : Peels D s) : Peels D (insert i s)

def flat (s : Finset (Fin m)) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ z ∉ s, K.Adj i z ↔ K.Adj j z

def fixedOff (D : SimpleGraph (Fin m)) (s : Finset (Fin m)) :=
  ∀ z ∉ s, ∀ j, D.Adj z j ↔ K.Adj z j

theorem shift_fixed {s : Finset (Fin m)} (hf : flat K s) (hu : u ∈ s) (hv : v ∈ s) :
    fixedOff K (graph K u v) s := by
  intro z hz j
  have hn : ¬ moves K u v z := fun h => h.2.2 ((hf v hv u hu z hz).mp h.2.1)
  have hu' : z ≠ u := by rintro rfl; contradiction
  have hv' : z ≠ v := by rintro rfl; contradiction
  change K.Adj (flip K u v j z) (flip K u v z j) ↔ _
  simp [flip,hn,Equiv.swap_apply_of_ne_of_ne hu' hv']

def miss (i : Fin m) := univ.filter fun z => ¬ K.Adj i z

theorem miss_le (i : Fin m) : (miss K i).card ≤ m := by simpa using card_le_univ (miss K i)

theorem cost_eq : (miss (graph K u v) u).card + cost K u v = (miss K u).card := by
  let S := univ.filter (moves K u v)
  have hh (z : Fin m) : (graph K u v).Adj u z ↔ K.Adj u z ∨ moves K u v z := by
    change K.Adj (flip K u v z u) (flip K u v u z) ↔ _
    by_cases hz : moves K u v z
    · simp [flip,hz,no_u,hz.2.1]
    · simp [flip,hz,no_u]
  have he : miss K u = miss (graph K u v) u ∪ S := by
    ext z
    simp only [miss,S,mem_union,mem_filter,mem_univ,true_and,hh]
    by_cases h : moves K u v z
    · simp [h,h.2.2]
    · simp [h]
  have hdis : Disjoint (miss (graph K u v) u) S := by
    rw [Finset.disjoint_left]
    intro z hz hs
    exact (mem_filter.mp hz).2 ((hh z).mpr (Or.inr (mem_filter.mp hs).2))
  rw [he,Finset.card_union_of_disjoint hdis]
  rfl

theorem smaller_flat {s : Finset (Fin m)} (hf : flat K s) (i : Fin m) (b : Bool)
    (h : ∀ j ∈ s.erase i, K.Adj i j ↔ b=true) : flat K (s.erase i) := by
  intro j hj t ht z hz
  by_cases hzi : z=i
  · subst z
    rw [K.adj_comm (v := i),K.adj_comm (v := i),h j hj,h t ht]
  · exact hf j (mem_erase.mp hj).2 t (mem_erase.mp ht).2 z
      (fun he => hz (mem_erase.mpr ⟨hzi,he⟩))

def fuel (s : Finset (Fin m)) (i : Fin m) := (m+1)*s.card + (miss K i).card

theorem compress (s : Finset (Fin m)) (hf : flat K s) (hu : s.Nonempty → u ∈ s) :
    ∃ D : SimpleGraph (Fin m), Peels D s ∧ fixedOff K D s ∧ edges D = edges K ∧
    homCount J K ≤ homCount J D + k^3 * exceptionBound k m * fuel K s u := by
  generalize hL : fuel K s u = L
  induction L using Nat.strong_induction_on generalizing K s u with
  | h L ih =>
    by_cases hne : s.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨K,Peels.empty,fun _ _ _ => Iff.rfl,rfl,Nat.le_add_right _ _⟩
    have hu' := hu hne
    by_cases peel : ∃ i ∈ s, ∃ b : Bool, ∀ j ∈ s.erase i, K.Adj i j ↔ b=true
    · obtain ⟨i,hi,b,hb⟩ := peel
      let t := s.erase i
      let r := if ht : t.Nonempty then ht.choose else u
      have hr (ht : t.Nonempty) : r ∈ t := by
        unfold r; rw [dite_eq_left ht]; exact ht.choose_spec
      have hlt : fuel K t r < L := by
        have hc : t.card+1=s.card := Finset.card_erase_add_one hi
        rw [← hL,fuel,fuel,← hc,Nat.mul_add,Nat.mul_one]
        have hle := miss_le K r
        omega
      obtain ⟨D,hp,hf',he,hd⟩ := ih _ hlt K r t (smaller_flat K hf i b hb) hr rfl
      have hi' : i ∉ t := notMem_erase _ _
      refine ⟨D,?_,?_,he,hd.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlt.le) _)⟩
      · have hpeel := Peels.add i b hi' (fun j hj => (hf' i hi' j).trans (hb j hj)) hp
        rwa [show insert i t=s from insert_erase hi] at hpeel
      · exact fun z hz j => hf' z (fun h => hz (mem_erase.mp h).2) j
    have hw : ∃ w ∈ s.erase u, ¬ K.Adj u w := by
      by_contra! hn
      exact peel ⟨u,hu',true,fun j hj => iff_of_true (hn j hj) rfl⟩
    obtain ⟨w,hw,hn⟩ := hw
    have hw' := (mem_erase.mp hw).2
    have hv : ∃ v ∈ s.erase w, K.Adj w v := by
      by_contra! hn'
      exact peel ⟨w,hw',false,fun j hj => iff_of_false (hn' j hj) (by decide)⟩
    obtain ⟨v,hv,hvw⟩ := hv
    have hv' := (mem_erase.mp hv).2
    have huv : u ≠ v := fun h => hn (h.symm ▸ hvw.symm)
    have hcost : 0 < cost K u v := card_pos.mpr
      ⟨w,mem_filter.mpr ⟨mem_univ _,(mem_erase.mp hw).1,hvw.symm,hn⟩⟩
    have hsum : fuel (graph K u v) s u + cost K u v = L := by
      rw [← hL, fuel, fuel, Nat.add_assoc,cost_eq]
    have hlt : fuel (graph K u v) s u < L := by omega
    have hout := shift_fixed K u v hf hu' hv'
    have hflat : flat (graph K u v) s := by
      intro i hi j hj z hz
      rw [(graph K u v).adj_comm (v := z),(graph K u v).adj_comm (v := z),
        hout z hz i,hout z hz j,K.adj_comm (u := z),K.adj_comm (u := z)]
      exact hf i hi j hj z hz
    obtain ⟨D,hp,hf',he,hd⟩ := ih _ hlt (graph K u v) u s hflat hu rfl
    refine ⟨D,hp,fun z hz j => (hf' z hz j).trans (hout z hz j),he.trans (same_edges K u v),?_⟩
    refine (local_bound J K u v huv).trans ((Nat.add_le_add_right hd _).trans_eq ?_)
    rw [← hsum]; ring

/-- The cumulative loss is at most 3 k³/m, uniformly in the initial graph. -/
theorem compress_density (hm : 0 < m) :
    ∃ D : SimpleGraph (Fin m), Peels D univ ∧ edges D = edges K ∧
      density J K ≤ density J D + 3*(k:ℝ)^3/m := by
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨D,hp,_,he,hd⟩ := compress J K i univ
    (fun _ _ _ _ z hz => False.elim (hz (mem_univ z))) (fun _ => mem_univ _)
  refine ⟨D,hp,he,?_⟩
  have hl : fuel K univ i ≤ 3*m^2 := by
    rw [fuel,card_univ,Fintype.card_fin]
    nlinarith [miss_le K i]
  have hs : exceptionBound k m * m^3 ≤ m^k := by
    unfold exceptionBound
    split
    · rw [← pow_add,Nat.sub_add_cancel (by assumption)]
    · simp
  have ha : homCount J K * m ≤ homCount J D * m + 3*k^3*m^k := by
    refine (Nat.mul_le_mul_right m hd).trans ?_
    rw [Nat.add_mul]
    apply Nat.add_le_add_left
    calc
      _ ≤ k^3*exceptionBound k m*(3*m^2)*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
      _ = 3*k^3*(exceptionBound k m*m^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold density
  field_simp
  rw [show 3*k^3*m^k=m^k*3*k^3 by ring] at ha
  exact_mod_cast ha

def padded (flag : Fin m → Bool) (i j : Fin m) := K.Adj i j ∨ (i=j ∧ flag i=true)

def wtOn (s : Finset (Fin m)) (i : Fin m) : ℝ := if i ∈ s then (s.card : ℝ)⁻¹ else 0

def Model (s : Finset (Fin m)) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (R : A → A → Prop) (w : A → ℝ) (e : ℝ)
      (p : A → Fin m) (flag : Fin m → Bool), Built R w e ∧
      (∀ a, w a ≠ 0 → p a ∈ s) ∧
      (∀ j, wtOn s j = ∑ a, if p a=j then w a else 0) ∧
      (∀ a b, w a ≠ 0 → w b ≠ 0 → (R a b ↔ padded K flag (p a) (p b)))

theorem single_model (i : Fin m) (b : Bool) : Model K {i} := by
  let d : ℝ := if b then 1 else 0
  have h := Built.seed d 0 (1-d) (by unfold d; split <;> norm_num) le_rfl
    (by unfold d; split <;> norm_num) (by ring)
  refine ⟨Fin 3,inferInstance,_,_,_,fun _ => i,fun _ => b,h,fun _ _ => by simp,?_,?_⟩
  · intro j
    by_cases he : i=j
    · subst j; simp [wtOn,Fin.sum_univ_succ]
    · simp [wtOn,he,Ne.symm he]
  · intro a c
    cases b <;> fin_cases a <;> fin_cases c <;> norm_num [padded,d]

theorem wt_insert {s : Finset (Fin m)} (hi : u ∉ s) (hs : s.Nonempty) (j : Fin m) :
    let x := ((s.card : ℝ)+1)⁻¹
    wtOn (insert u s) j = (if u=j then x else 0) + (1-x)*wtOn s j := by
  intro x
  have hn : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  by_cases h : u=j
  · subst j; simp [wtOn,hi,x]
  by_cases hj : j ∈ s
  · simp [wtOn,x,h,hj,hi]
    field_simp; ring
  · simp [wtOn,h,Ne.symm h,hj]

theorem extend_model {s : Finset (Fin m)} (hi : u ∉ s) (hs : s.Nonempty)
    (b : Bool) (h : ∀ j ∈ s, K.Adj u j ↔ b = true) (ht : Model K s) :
    Model K (insert u s) := by
  obtain ⟨A,inst,R,w,e,p,flag,hb,hp,hw,hr⟩ := ht
  have hw1 := (built_valid hb).2.2.1
  let x := ((s.card : ℝ)+1)⁻¹
  have hx : x ∈ Set.Icc (0:ℝ) 1 := by
    unfold x
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by simp)⟩
  let q (a : Bool × A) := if a.1 then u else p a.2
  let f (i : Fin m) := if i=u then b else flag i
  have hh (a : Bool × A) (ha : liftedWeight w x a ≠ 0) : p a.2 ∈ s :=
    hp a.2 (right_ne_zero_of_mul ha)
  refine ⟨Bool × A,inferInstance,_,_,_,q,f,Built.step hb b x hx,?_,?_,?_⟩
  · intro a ha
    unfold q; split
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hh a ha)
  · intro j
    rw [wt_insert u hi hs j,Fintype.sum_prod_type,Fintype.sum_bool,hw]
    simp only [q,liftedWeight,ite_true,Bool.false_eq_true,ite_false]
    congr 1
    · by_cases he : u=j <;> simp [he,← Finset.mul_sum,hw1,x]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases he : p a=j <;> simp [he,x]
  · rintro ⟨r,a⟩ ⟨t,c⟩ ha hc
    have h1 : p a ∈ s := hh _ ha
    have h2 : p c ∈ s := hh _ hc
    have h3 : p a ≠ u := by rintro he; exact hi (he ▸ h1)
    have h4 : p c ≠ u := by rintro he; exact hi (he ▸ h2)
    have h5 : K.Adj (p a) u ↔ b = true := (K.adj_comm _ _).trans (h _ h1)
    have h6 := hr a c (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hc)
    cases r <;> cases t <;> simp [liftedRel,q,padded,f,h3,Ne.symm h4,h _ h2,h5] at h6 ⊢
    exact h6

theorem peels_model {s : Finset (Fin m)} (h : Peels K s) (hs : s.Nonempty) : Model K s := by
  induction h with
  | empty => simp at hs
  | @add t i b hi ht _ ih =>
    by_cases hn : t.Nonempty
    · exact extend_model K i hi hn b ht (ih hn)
    · rw [not_nonempty_iff_eq_empty.mp hn,insert_empty_eq]
      exact single_model K i b

theorem diagonal_lower (flag : Fin m → Bool) :
    density J K ≤ countW J (padded K flag) (fun _ => (m:ℝ)⁻¹) := by
  rw [← uniform_host]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases h : ∀ i j, J.Adj i j → K.Adj (f i) (f j)
  · rw [ite_eq_left h,ite_eq_left (show ∀ i j, J.Adj i j → padded K flag (f i) (f j)
        from fun i j h' => Or.inl (h i j h'))]
  · rw [ite_eq_right h]; split <;> positivity

theorem diagonal_upper (flag : Fin m → Bool) (hm : 0 < m) :
    countW Ktwo (padded K flag) (fun _ => (m:ℝ)⁻¹) ≤ edges K + (m:ℝ)⁻¹ := by
  have hs (i j : Fin m) (h : padded K flag i j) : padded K flag j i := by
    rcases h with h | ⟨rfl,h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨rfl,h⟩
  rw [← edge_hom,← uniform_host,count_edge _ _ hs,count_edge _ _ (fun _ _ h => h.symm)]
  let x := (m:ℝ)⁻¹
  have he : (∑ i : Fin m, ∑ j : Fin m, if i=j then x*x else 0) = x := by
    simp [x]; field_simp
  refine le_trans ?_ (le_of_eq (congrArg (_ + ·) he))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i=j
  · subst j; simp [x]; split <;> first | exact le_rfl | positivity
  · simp [padded,hij]

theorem region_point (hm : 0 < m) :
    ∃ b : ℝ, |b-edges K| ≤ (m:ℝ)⁻¹ ∧
      (b,density J K - 3*(k:ℝ)^3/m) ∈ thresholdRegion J := by
  obtain ⟨D,hp,he,ht⟩ := compress_density J K hm
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨A,inst,R,w,e,p,flag,hb,_,hw,hr⟩ := peels_model D hp hu
  have equiv (r : ℕ) (F : SimpleGraph (Fin r)) :
      countW F R w = countW F (padded D flag) (fun _ => (m:ℝ)⁻¹) := by
    apply collapse F _ _ _ _ p _ hr
    intro j; simpa [wtOn] using hw j
  have hd := diagonal_lower Ktwo D flag
  rw [show density Ktwo D = edges D from edge_hom D,he] at hd
  refine ⟨countW Ktwo R w,?_,A,inst,R,w,e,hb,rfl,?_⟩
  · rw [equiv,abs_of_nonneg (sub_nonneg.mpr hd)]
    have h' := diagonal_upper D flag hm
    rw [he] at h'; linarith
  · change density J K - 3*(k:ℝ)^3/m ≤ _
    rw [equiv]
    exact (sub_le_iff_le_add.mpr ht).trans (diagonal_lower J D flag)

def projection (m r : ℕ) (i : Fin (m*r)) := (finProdFinEquiv.symm i).1

theorem blowup (r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    density J (K.comap (projection m r)) = density J K := by
  rw [← uniform_host,← uniform_host]
  apply collapse J _ _ _ _ (projection m r)
  · intro j
    let g (p : Fin m × Fin r) : ℝ := if p.1=j then ((m*r : ℕ) : ℝ)⁻¹ else 0
    have h : (∑ i, if projection m r i=j then ((m*r : ℕ) : ℝ)⁻¹ else 0) = ∑ p, g p := by
      refine Fintype.sum_equiv finProdFinEquiv.symm _ g fun _ => rfl
    rw [h,Fintype.sum_prod_type,Finset.sum_comm]
    simp [g]
    field_simp
  · intros; rfl

theorem approximation : ThresholdApprox := by
  intro n F m G hm
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt ((1 + 3*(n:ℝ)^3)/ε)
  have hr0 : 0 < r := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < _) hr
  have hm' : 0 < m*r := Nat.mul_pos hm hr0
  have hlarge : 1 + 3*(n:ℝ)^3 < ((m*r : ℕ) : ℝ)*ε := by
    apply (div_lt_iff₀ hε).mp
    exact hr.trans_le (by exact_mod_cast Nat.le_mul_of_pos_left r hm)
  let D := G.comap (projection m r)
  have he : edges D = edges G := by rw [← edge_hom,← edge_hom]; exact blowup Ktwo G r hm hr0
  obtain ⟨b,hb,h⟩ := region_point F D hm'
  rw [he] at hb
  rw [show density F D = density F G from blowup F G r hm hr0] at h
  refine ⟨_,h,?_⟩
  have hpos : (0:ℝ) < (m*r : ℕ) := by exact_mod_cast hm'
  rw [Prod.dist_eq,max_lt_iff]
  constructor
  · change dist (edges G) b < ε
    rw [dist_comm,Real.dist_eq]
    apply hb.trans_lt
    rw [← one_div, div_lt_iff₀ hpos]
    nlinarith [show (0:ℝ) ≤ (n:ℝ)^3 by positivity]
  · change dist (density F G) (density F G - 3*(n:ℝ)^3/(m*r : ℕ)) < ε
    rw [Real.dist_eq,sub_sub_cancel,abs_of_nonneg (by positivity),div_lt_iff₀ hpos]
    nlinarith

end Shift

end DaySarkar
end
