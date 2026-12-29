module

public import GSH.Mixed.Geom.LabelReceive
public import GSH.Mixed.Geom.Relabel

@[expose] public section

/-! Restore external assignments on a true pair of projected
words. No agreement of assignments in the forgotten initial
region is required. -/
set_option autoImplicit false
namespace GSH.Joining.Labels
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}

variable {D' : Type} {h : D → D'} {t' u' : Geom.Tape α M D' g.d}

variable {G : Almanac T R s C L D'} {hd : Listed D}
    {a' b' w' v' : Geom.Tape α M D' g.d}


variable {K : Geom.Control R} {u₁ u₂ : Word α}
    {o₁ o₂ : Run α → Prior → D} {d₁ d₂ : Run α → Prior → D'}

theorem raise_lit (h : D → D') (erases : ∀ x p, h (o₁ x p)=d₁ x p)
    (lit : LitSuffix T K u₁ a d₁ t') :
    LitSuffix T K u₁ a o₁ (K.project u₁ T o₁) := by
  refine ⟨lit.bank,rfl,lit.light.1,?_⟩
  intro i lo hi
  rw [←sight h,K.relabel_project,show (fun x p => h (o₁ x p))=d₁ from funext
    (fun x => funext (erases x)),←lit.text]
  exact lit.light.2 _ lo hi

theorem raise_pair (h : D → D') (erases : ∀ x p, h (o₁ x p)=d₁ x p)
    (erases' : ∀ x p, h (o₂ x p)=d₂ x p) (same : TwinSuffix T K u₁ u₂ a b d₁ d₂ u' v')
    (copies : Copies K u₁ u₂ a b o₁ o₂) :
    TwinSuffix T K u₁ u₂ a b o₁ o₂ (K.project u₁ T o₁) (K.project u₂ T o₂) :=
  ⟨raise_lit h erases same.left,raise_lit h erases' same.right,same.slide,copies⟩

theorem supplied (hd : Listed D) (h : D → D') (fin : G.Final)
    (endAt : Boundary.AtLast G) (small : L≤80*g.base)
    (start : CommonCut G t' a' w' (K.coord u₁ a) k)
    (room : inwardSpace s g C (n+345))
    (cover : Protected R t' u' (K.coord u₁ a) (Trial.reach g))
    (same : TwinSuffix T K u₁ u₂ a b d₁ d₂ u' v')
    (copies : Copies K u₁ u₂ a b o₁ o₂)
    (erases : ∀ x p, h (o₁ x p)=d₁ x p) (erases' : ∀ x p, h (o₂ x p)=d₂ x p) :
    ∃ z, Assigned G h a' w' (K.project u₁ T o₁) (K.project u₂ T o₂) z
      (K.coord u₁ a) (K.coord u₂ b) k n := by
  refine matched hd fin endAt start room ?_ small (raise_pair h erases erases' same copies)
  rw [K.relabel_project,show (fun x p => h (o₁ x p))=d₁ from funext
    (fun x => funext (erases x)),←same.left.text]
  exact cover

end
end GSH.Joining.Labels
