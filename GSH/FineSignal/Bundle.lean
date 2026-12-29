module

public import GSH.FineSignal.Test

@[expose] public section

/-!
Assemble the preliminary report and both extra layers. The
preliminary tag alphabet does not grow when these extra digits
are used. Every extra digit remains a signed complementary pair.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scheme
open Pack Signals Count
variable {L H D : Type} {r : Int}
variable (S : Scheme L H D r)

abbrev J := S.G.I ⊕ S.I
abbrev Vec := GSH.Pack.Vec S.J

def pre (x : S.Vec) : S.G.X := fun i => x (.inl i)
def extra (x : S.Vec) : S.X := fun i => x (.inr i)

def base : Base S.J where
  B
    | .inl i => S.G.base.B i
    | .inr _ => S.pal.B
  pos := by
    rintro (i|i)
    · exact S.G.base.pos i
    · exact S.pal.pos

def Lhs (t : S.T) (x : S.Vec) := S.G.L t (S.pre x) ∧ S.left t (S.extra x)
def Rhs (t : S.T) (y : S.Vec) := S.G.R t (S.pre y) ∧ S.right t (S.extra y)

theorem listed : Listed S.J := S.G.idx.sumType S.indices

noncomputable def seq := (thin S.listed.choose).choose
theorem nd : S.seq.Nodup := (thin S.listed.choose).choose_spec.1
theorem every (i : S.J) : i∈S.seq :=
  ((thin S.listed.choose).choose_spec.2.2 i).mpr (S.listed.choose_spec i)

noncomputable def tuples : Tuples L D r 0 where
  C := L × Fin 7
  T := S.T
  I := S.J
  tags := S.G.A.listed
  seq := S.seq
  nd := S.nd
  all := S.every
  base := S.base
  primary := Prod.fst
  label := S.G.lab
  aux := S.G.aux
  claim := S.G.claim
  read := fun z => S.G.read (S.pre z)
  L := S.Lhs
  R := S.Rhs
  lb := by
    rintro t x h (i|i)
    · exact (S.G.digit _ i).lb (h.1.1 i)
    · exact (S.slot _ i).lb (h.2 i)
  rb := by
    rintro t y h (i|i)
    · exact (S.G.digit _ i).rb (h.1.1 i)
    · exact (S.slot _ i).rb (h.2 i)
  agree := by
    intro t x y l h
    obtain ⟨valid,ok,omitLabel⟩ := Layout.agree l.1 h.1
    refine ⟨?_,ok,omitLabel⟩
    rintro (i|i)
    · exact valid _
    · exact (S.slot _ i).good (l.2 i) (h.2 i)
  cross := by
    intro t u x y z neq l h e
    exact Layout.cross neq l.1 h.1 (z:=S.pre z) (fun i => e (.inl i))
  cover := by
    intro z ok a d js len
    obtain ⟨t,x,y,label,aux,l,h,eq,_⟩ := S.G.cover (clones L 0)
      (S.pre z) (fun i => ok (.inl i)) a d [] (Nat.le_refl 0)
    obtain ⟨u,v,g,s,sum⟩ := S.full t (S.extra z) (fun i => ok (.inr i))
    refine ⟨t,Sum.elim x u,Sum.elim y v,label,aux,⟨l,g⟩,⟨h,s⟩,?_,?_⟩
    · funext i
      cases i with
      | inl i => exact congrFun eq i
      | inr i => exact congrFun sum i
    · have : js=[] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this]

end GSH.FineSignal.Scheme
