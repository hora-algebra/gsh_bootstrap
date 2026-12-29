module

public import GSH.Mixed.Geom.Layout

@[expose] public section

/-!
The short preview is selected by raw overlap. Its longer bit is
used only when a deletion takes place. The coordinate arguments
store copy indices, not positions of potentially moved stamps.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High
open scoped Classical
noncomputable section

namespace Run
variable {α : Type} {g : RawScale} (A : Run α) (R : Raw α g)
  (w : Word α)

def Sees (B : Run α) : Prop :=
  A ≠ B ∧ B.Yes R w (10*g.d) ∧ B.start R ≤ A.stop R ∧ A.stop R ≤ B.start R + 2*g.d

def preview : Option (Run α) :=
  if h : ∃ B, A.Sees R w B then some h.choose else none

def target : Nat :=
  match A.preview R w with
  | none => A.stop R
  | some B => B.start R

def short : Nat := (A.target R w - A.start R)/A.q

variable {R}
def Long (K : Control R) (i : Nat) : Prop :=
  ∃ B : Run α, A.Sees R w B ∧ 45*K.C ≤ B.count R ∧ i ≤ A.count R ∧ B.Aligned R (A.pos R i)

def anchor (K : Control R) : Nat :=
  if h : ∃ i, A.Long w K i then h.choose else A.count R

variable {A w} {B D : Run α} {L L' i j : Nat} {K : Control R}

theorem Sees.unique (a : A.Sees R w B) (b : A.Sees R w D) : B=D := by
  have := g.positive
  obtain ⟨_,s,_,_⟩ := a
  obtain ⟨_,t,_,_⟩ := b
  have := s.inner (by omega)
  have := t.inner (by omega)
  have := s.span
  have := t.span
  have := s.offset
  have := t.offset
  exact s.unique t (by omega)

theorem Sees.earlier (a : A.Yes R w L) (l : 4*g.d ≤ L)
    (s : A.Sees R w B) : A.Before B := by
  have := g.positive
  have := a.span
  obtain ⟨_,s,_,_⟩ := s
  exact (a.earlier s l (by omega)).mpr (by omega)

theorem Yes.sees (a : A.Yes R w L) (b : B.Yes R w L')
    (la : 0<L) (lb : 10*g.d≤L') (o : A.Before B)
    (touch : B.start R ≤ A.stop R) : A.Sees R w B := by
  refine ⟨?_,b.thin lb,touch,Nat.le_of_lt (a.ordered_aligned b la (by omega) o)⟩
  intro h
  subst B
  unfold Before at o
  omega

theorem preview_some : A.preview R w = some B ↔ A.Sees R w B := by
  unfold preview
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun b => h.choose_spec.unique b⟩
  next h =>
    exact ⟨fun e => by contradiction,fun b => (h ⟨_,b⟩).elim⟩

theorem Sees.target_eq (a : A.Sees R w B) : A.target R w = B.start R := by
  simp [target,preview_some.mpr a]

theorem target_bounds (A : Run α) (R : Raw α g) (w : Word α) :
    A.target R w ≤ A.stop R ∧ A.stop R ≤ A.target R w + 2*g.d := by
  unfold target
  cases e : A.preview R w with
  | none => simp
  | some B => exact (preview_some.mp e).2.2

theorem Yes.short_bounds (a : A.Yes R w L) (l : 2*g.d ≤ L) :
    A.pos R (A.short R w) ≤ A.target R w ∧
    A.target R w < A.pos R (A.short R w) + A.q := by
  have := A.target_bounds R w
  have := a.span
  have e := Nat.mod_add_div (A.target R w-A.start R) A.q
  rw [Nat.mul_comm A.q] at e
  have := Nat.mod_lt (A.target R w-A.start R) a.positive
  unfold short pos
  omega

theorem Yes.short_end (a : A.Yes R w L) (l : 2*g.d ≤ L) :
    A.short R w ≤ A.count R ∧ (A.count R - A.short R w)*A.q ≤ 3*g.d := by
  have h := A.target_bounds R w
  have i := a.short_bounds l
  have q := a.small
  have s := a.pos_le.mp (Nat.le_trans i.1 h.1)
  refine ⟨s,?_⟩
  have := A.pos_diff R s
  change A.stop R = _ at this
  omega

theorem Yes.short_next (a : A.Yes R w L) (b : B.Yes R w L')
    (la : 2*g.d ≤ L) (lb : 10*g.d≤L') (o : A.Before B) :
    A.pos R (A.short R w) ≤ B.start R := by
  have := g.positive
  have t := a.short_bounds la
  by_cases h : B.start R ≤ A.stop R
  · rw [(a.sees b (by omega) lb o h).target_eq] at t
    exact t.1
  · have := A.target_bounds R w
    omega

theorem Long.unique (a : A.Yes R w L) (l : 0<L)
    (h : A.Long w K i) (j' : A.Long w K j) : i=j := by
  obtain ⟨B,b,_,il,ih⟩ := h
  obtain ⟨D,u,_,jl,jh⟩ := j'
  have := b.unique u
  subst D
  have := g.positive
  have e := a.common b.2.1 l (by omega) b.1
    (x:=A.pos R i) (y:=A.pos R j)
    ⟨i,il,rfl⟩ ih ⟨j,jl,rfl⟩ jh
  exact Nat.le_antisymm (a.pos_le.mp (Nat.le_of_eq e)) (a.pos_le.mp (Nat.le_of_eq e.symm))

theorem Long.anchor_eq (a : A.Yes R w L) (l : 0<L)
    (h : A.Long w K i) : A.anchor w K = i := by
  unfold anchor
  split
  next t => exact Long.unique a l t.choose_spec h
  next t => exact (t ⟨_,h⟩).elim

theorem anchor_cases (A : Run α) (w : Word α) (K : Control R) :
    A.anchor w K = A.count R ∨ A.Long w K (A.anchor w K) := by
  unfold anchor
  split
  next h => exact Or.inr h.choose_spec
  next _ => exact Or.inl rfl

theorem Yes.anchor_bounds (a : A.Yes R w L) (K : Control R)
    (l : 2*g.d ≤ L) :
    A.short R w ≤ A.anchor w K ∧ A.anchor w K ≤ A.count R := by
  rcases A.anchor_cases w K with e | ⟨B,b,_,le,m⟩
  · exact ⟨e.symm ▸ (a.short_end l).1,Nat.le_of_eq e⟩
  · have t := a.short_bounds l
    rw [b.target_eq] at t
    exact ⟨a.pos_le.mp (Nat.le_trans t.1 m.bounds.1),le⟩

theorem Yes.junction (a : A.Yes R w L) (b : B.Yes R w L')
    (K : Control R) (la : 2*g.d ≤ L) (lb : 10*g.d≤L')
    (o : A.Before B) (many : 45*K.C ≤ B.count R)
    (ai : i ≤ A.count R) (bi : B.Aligned R (A.pos R i)) :
    A.anchor w K = i := by
  have := g.positive
  have touch := Nat.le_trans bi.bounds.1
    (show A.pos R i ≤ A.stop R from pos_mono ai)
  exact Long.anchor_eq a (by omega) ⟨B,a.sees b (by omega) lb o touch,many,ai,bi⟩

end Run
end
end GSH.Mixed.Geom
