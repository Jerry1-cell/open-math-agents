import Mathlib

namespace E19FiveZero

abbrev V := Fin 12
abbrev Pair := V × V

def active (p : Pair) : Bool := decide (p.1.val < 9 ∧ 5 ≤ p.2.val)

def lower (p : Pair) : ℕ :=
  23 - (if p.1.val < 9 then 2 else 0) - (if p.2.val < 5 then 10 else 11)

private def positiveRank (x j : ℕ) : ℕ :=
  if x = 9 then 2+j else if x = 10 then 2+(j+2)%7 else 1+(j+4)%7

private def fixedRow (x y : ℕ) : ℕ :=
  if x < 9 then (y + (x-4)) % 5
  else if 5 ≤ y then positiveRank x (y-5)
  else if x = 9 then (if y < 2 then y else y+7)
  else if x = 10 then (if y = 2 ∨ y = 3 then y-2 else if y < 2 then 9+y else 11)
  else if y = 4 then 0 else 8+y

private def fixedCol (x y : ℕ) : ℕ :=
  if y < 5 then
    if x < 9 then 2+(8-(x+y)%9)
    else
      let bottom := 9+y/2
      if x = bottom then 11 else if x < bottom then x-9 else x-10
  else
    let ranks := [positiveRank 9 (y-5), positiveRank 10 (y-5), positiveRank 11 (y-5)]
    let earlier := (ranks.filter (fun j => decide (positiveRank x (y-5) < j))).length
    if earlier = 0 then 0 else 4+earlier

/-- The active graph is colored locally with four colors, numbered 0 through 3. -/
def rowScore (p : Pair) (c : Fin 4) : ℕ :=
  if active p then 5+c.val else fixedRow p.1.val p.2.val

def colScore (p : Pair) (c : Fin 4) : ℕ :=
  if active p then 1+(3-c.val) else fixedCol p.1.val p.2.val

private theorem scores_fit :
    ∀ (x y : V) (c : Fin 4), rowScore (x,y) c + colScore (x,y) c < lower (x,y) := by
  decide

private theorem row_fixed_sep : ∀ (x y z : V),
    active (x,y) = false → active (x,z) = false →
    fixedRow x.val y.val = fixedRow x.val z.val → y = z := by decide

private theorem col_fixed_sep : ∀ (x w y : V),
    active (x,y) = false → active (w,y) = false →
    fixedCol x.val y.val = fixedCol w.val y.val → x = w := by decide

private theorem row_slots : ∀ (x y : V), x.val < 9 → active (x,y) = false →
    fixedRow x.val y.val < 5 := by decide

private theorem col_slots : ∀ (x y : V), 5 ≤ y.val → active (x,y) = false →
    fixedCol x.val y.val = 0 ∨ 5 ≤ fixedCol x.val y.val := by decide

/-- Four labels proper on the active A–P edges suffice to give strict preference
scores on any subgraph of the 12-by-12 family, with bounds 11, 10, 13, 12. -/
theorem exists_ranks_of_four_coloring (G : Finset Pair) (color : ↥G → Fin 4)
    (proper : ∀ e f : ↥G, active e.val = true → active f.val = true →
      (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) → color e = color f → e = f) :
    ∃ row col : ↥G → ℕ,
      (∀ e f, e.val.1 = f.val.1 → row e = row f → e = f) ∧
      (∀ e f, e.val.2 = f.val.2 → col e = col f → e = f) ∧
      ∀ e, row e + col e < lower e.val := by
  refine ⟨fun e => rowScore e.val (color e), fun e => colScore e.val (color e), ?_, ?_,
    fun e => scores_fit e.val.1 e.val.2 _⟩
  · intro e f same h
    cases he : active e.val <;> cases hf : active f.val
    · simp only [rowScore, he, hf, Bool.false_eq_true, ↓reduceIte] at h
      exact Subtype.ext (Prod.ext same (row_fixed_sep e.val.1 e.val.2 f.val.2 he
        (same ▸ hf) (same ▸ h)))
    · have hx : f.val.1.val < 9 := ((of_decide_eq_true hf) : _ ∧ _).1
      have hh := row_slots e.val.1 e.val.2 (same ▸ hx) he
      simp only [rowScore, he, hf, Bool.false_eq_true, ↓reduceIte] at h
      omega
    · have hx : e.val.1.val < 9 := ((of_decide_eq_true he) : _ ∧ _).1
      have hh := row_slots f.val.1 f.val.2 (same ▸ hx) hf
      simp only [rowScore, he, hf, Bool.false_eq_true, ↓reduceIte] at h
      omega
    · apply proper e f he hf (Or.inl same)
      apply Fin.ext
      simpa [rowScore, he, hf] using h
  · intro e f same h
    cases he : active e.val <;> cases hf : active f.val
    · simp only [colScore, he, hf, Bool.false_eq_true, ↓reduceIte] at h
      exact Subtype.ext (Prod.ext (col_fixed_sep e.val.1 f.val.1 e.val.2 he
        (same ▸ hf) (same ▸ h)) same)
    · have hy : 5 ≤ f.val.2.val := ((of_decide_eq_true hf) : _ ∧ _).2
      have hh := col_slots e.val.1 e.val.2 (same ▸ hy) he
      have hc := (color f).isLt
      simp only [colScore, he, hf, Bool.false_eq_true, ↓reduceIte] at h
      omega
    · have hy : 5 ≤ e.val.2.val := ((of_decide_eq_true he) : _ ∧ _).2
      have hh := col_slots f.val.1 f.val.2 (same ▸ hy) hf
      have hc := (color e).isLt
      simp only [colScore, he, hf, Bool.false_eq_true, ↓reduceIte] at h
      omega
    · apply proper e f he hf (Or.inr same)
      apply Fin.ext
      have hc := (color e).isLt
      have hd := (color f).isLt
      simp only [colScore, he, hf, ↓reduceIte] at h
      omega

#print axioms exists_ranks_of_four_coloring
end E19FiveZero
