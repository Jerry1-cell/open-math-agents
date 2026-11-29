import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3

/-! Separate rational changes of model from the two-isogeny descent calculation. The short-model hypothesis retains both doubling identities and both quartic kernel certificates. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H1_R1
open WeierstrassCurve

def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (v : VariableChange ℚ),
    Nonempty ((v • E).tateShafarevich ≃+ E.tateShafarevich)

def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p % 8 = 3 →
    let E : Affine ℚ := ⟨0,0,0,-(p:ℚ),0⟩
    let F : Affine ℚ := ⟨0,0,0,4*(p:ℚ),0⟩
    let point := fun (K : Type) [Field K] [CharZero K] (b : ℤ) (x : ℚ) => ∃ u v w : K, (u≠0 ∨ v≠0) ∧ w^2=(x:K)*u^4+((b:K)/(x:K))*v^4
    let presented (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (b : ℤ) :=
      ∀ z : A, f z=0 → ∃ x : ℚ, x≠0 ∧ point ℝ b x ∧
        (∀ (l : ℕ) [Fact l.Prime],point ℚ_[l] b x) ∧ (point ℚ b x → z=0)
    ∃ (f : E.tateShafarevich →+ F.tateShafarevich) (g : F.tateShafarevich →+ E.tateShafarevich),
      (∀ z, g (f z)=(2:ℕ) • z) ∧ (∀ z, f (g z)=(2:ℕ) • z) ∧
      presented _ _ f (4*(p:ℤ)) ∧ presented _ _ g (-(p:ℤ))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3.H1 := by
  intro hmodel hshort p inst hp v
  let E : Affine ℚ := ⟨0,0,0,-(p:ℚ),0⟩
  let F : Affine ℚ := ⟨0,0,0,4*(p:ℚ),0⟩
  have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr inst.out.ne_zero
  let _ : E.IsElliptic := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3.model_elliptic _ (neg_ne_zero.mpr hn)
  let _ : F.IsElliptic := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3.model_elliptic _ (mul_ne_zero (by norm_num) hn)
  obtain ⟨e⟩ := hmodel E v
  obtain ⟨d⟩ := hmodel F v
  obtain ⟨f,g,hgf,hfg,hkf,hkg⟩ := hshort p hp
  let f' := d.symm.toAddMonoidHom.comp (f.comp e.toAddMonoidHom)
  let g' := e.symm.toAddMonoidHom.comp (g.comp d.toAddMonoidHom)
  refine ⟨f',g',?_,?_,?_,?_⟩
  · intro z
    change e.symm (g (d (d.symm (f (e z))))) = _
    rw [d.apply_symm_apply, hgf, map_nsmul, e.symm_apply_apply]
  · intro z
    change d.symm (f (e (e.symm (g (d z))))) = _
    rw [e.apply_symm_apply, hfg, map_nsmul, d.symm_apply_apply]
  · intro z hz
    have hzero : f (e z) = 0 := by
      change d.symm (f (e z)) = 0 at hz
      simpa using congrArg d hz
    obtain ⟨x,hx,hr,hl,hs⟩ := hkf (e z) hzero
    exact ⟨x,hx,hr,hl,fun hw ↦ e.injective ((hs hw).trans e.map_zero.symm)⟩
  · intro z hz
    have hzero : g (d z) = 0 := by
      change e.symm (g (d z)) = 0 at hz
      simpa using congrArg e hz
    obtain ⟨x,hx,hr,hl,hs⟩ := hkg (d z) hzero
    exact ⟨x,hx,hr,hl,fun hw ↦ d.injective ((hs hw).trans d.map_zero.symm)⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H1_R1
