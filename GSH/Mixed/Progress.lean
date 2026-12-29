module

public import GSH.Mixed.Supply

@[expose] public section

/-!
Progress from local supply. Every intermediate demand arises
from a previous placement. The placement and its supplied right
fields are fixed before making any later trial.
-/
set_option autoImplicit false
namespace GSH.Mixed.Tests
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α I K S M V L R : Type} {g : RawScale} {A : Raw α g}
  {D : Reading α S K V R} {E : Engine I K S M V} {T : Action α M V}
  {J : Tests α V L R} {i : V ⊕ R} {w : Word α} {p t u : Nat}

def along (J : Tests α V L R) (A : Raw α g) (i : V ⊕ R) (w : Word α) :=
  ∃ whole p q, w=whole.drop p ∧ (A.layout whole).Route p q ∧ J.Origin A whole p q i

theorem split_drop (w : Word α) (earlier : p ≤ t) :
    w.drop p=part w p t++w.drop t := by
  unfold part
  rw [←show (w.drop p).drop (t-p)=w.drop t by
    rw [List.drop_drop,Nat.add_sub_of_le earlier],List.take_append_drop]

theorem Supply.progress (ok : J.Supply A) (D : Reading α S K V R)
    (E : Engine I K S M V) (T : Action α M V) :
    (J.system g A D E T).Progress (J.along A) where
  initial := fun x w => ⟨w,0,0,List.drop_zero.symm,A.circuit w,.start x⟩
  step := by
    rintro i w ⟨whole,p,q,rfl,route,entry⟩
    cases route with
    | done _ _ limit =>
      obtain ⟨positive,endView⟩ := entry.closes
      exact Or.inl ⟨_,positive,by rw [List.length_drop]; omega,endView,rfl⟩
    | @step _ _ a offer access space next =>
      obtain ⟨t,u,put,l,r,_,side,sent,seen⟩ :=
        ok.place (w:=whole) (a:=a) ⟨entry,offer,access,space⟩
      obtain ⟨pos,room,bound,later,order⟩ := space t u put.fits
      have full : (part whole p t).length=t-p := by
        rw [part,List.length_take,List.length_drop]
        omega
      have length : 0<(part whole p t).length := by omega
      have incoming := entry.intermediate pos room (by omega)
      have newStart : J.Origin A whole u (a.need g whole.length) (.inr r) :=
        .arrive offer put side later seen
      refine Or.inr ⟨part whole p t,part whole t u,whole.drop u,r,
        ⟨length,by omega,incoming,l,sent⟩,put.pads,?_,length,
        whole,u,a.need g whole.length,rfl,next _ _ put.fits,newStart⟩
      exact (split_drop whole (Nat.le_of_lt pos)).trans
        (congrArg (List.append (part whole p t)) (split_drop whole order))
end
end GSH.Mixed.Tests
