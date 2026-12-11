import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (beta : ℝ), beta ∈ Set.Icc 0 1 →
      let profilePoints : Set (ℝ × ℝ) :=
        {p | ∃ (n : ℕ) (H : SimpleGraph (Fin n)), 0 < n ∧
          p = ((Nat.card {a : Fin n × Fin n // H.Adj a.1 a.2} : ℝ) / (n : ℝ) ^ 2,
            (Nat.card {f : Fin v → Fin n // ∀ i j : Fin v, G.Adj i j → H.Adj (f i) (f j)} : ℝ) /
              (n : ℝ) ^ v)}
      let tValue : ℝ → ℝ := fun q =>
        let nonRed := Real.sqrt (1 - beta * (1 - q ^ 2))
        let yellow := Real.sqrt beta * q
        let red := 1 - nonRed
        let blue := nonRed - yellow
        let weight : Fin 3 → ℝ := fun c =>
          if c.val = 0 then red else if c.val = 1 then yellow else blue
        Finset.univ.sum (fun c : Fin v → Fin 3 =>
          if ∀ i j : Fin v, G.Adj i j → (c i).val + (c j).val ≤ 2 then
            Finset.univ.prod (fun i : Fin v => weight (c i))
          else 0)
      sSup {d : ℝ | (beta, d) ∈ closure profilePoints} =
        sSup (Set.image tValue (Set.Icc (0 : ℝ) 1))
