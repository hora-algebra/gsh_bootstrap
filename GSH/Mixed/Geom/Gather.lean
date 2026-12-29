module

public import GSH.Mixed.Geom.Concatenate

@[expose] public section

/-!
From an arbitrary list of literal pads to the grouped chronological
decomposition. This is the inverse of the pad construction used
at a prescribed low cut, with no homogeneity assumption on the
intervening pads.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b c n : Nat}

theorem split_part {u v : Word α} (order : a≤b) (live : b≤w.length)
    (eq : part w a b=u++v) :
    ∃ c, a≤c ∧ c≤b ∧ part w a c=u ∧ part w c b=v := by
  have size := congrArg List.length eq
  rw [part_length w live,List.length_append] at size
  have lo : a≤a+u.length := by omega
  have hi : a+u.length≤b := by omega
  exact ⟨_,lo,hi,List.append_inj ((part_append w lo hi).trans eq)
    (by rw [part_length w (by omega)];omega)⟩

namespace Group

theorem gather (offset : OffsetCovariant R) (K : Control R)
    (order : a≤b) (live : b≤w.length) (pad : Iter R.pad (part w a b)) :
    a=b ∨ ∃ B l, Sequence K w B l ∧ B.first R=a ∧ endAt R B l=b := by
  generalize eq : part w a b = z at pad
  induction pad generalizing a with
  | nil =>
    have size := congrArg List.length eq
    rw [part_length w live,List.length_nil] at size
    exact Or.inl (by omega)
  | cons raw _ ih =>
    obtain ⟨c,left,right,eq₁,eq₂⟩ := split_part order live eq
    have here : PadRange R w a c := ⟨left,by omega,by rw [eq₁];exact raw⟩
    obtain ⟨B,h,start,finish,pos⟩ := here.group offset K
    right
    rcases ih right eq₂ with done|⟨Q,l,z,origin,last⟩
    · exact ⟨B,[],.final h (by omega),start,by rw [endAt,finish,done]⟩
    obtain ⟨D,r,m,atD,atEnd⟩ := z.join h (by omega) (finish.trans origin.symm)
    exact ⟨D,r,m,atD.trans start,atEnd.trans last⟩

namespace Sequence
variable {B : Group α} {l : List (Group α)} (h : Sequence K w B l)
include h

theorem member (e : F∈runs B l) :
    F.Yes R w (2*K.pre) ∧ 45*K.C≤F.count R := by
  induction h with
  | @final Q good pos =>
    have : F=Q.run := by simpa [runs] using e
    subst F
    exact ⟨good.1,good.many pos⟩
  | @cons Q X l m pos _ ih =>
    rcases List.mem_cons.mp e with rfl|tail
    · exact ⟨m.left.1,m.left.many pos⟩
    · exact ih tail

theorem within {Q : Group α} (eq : Q∈B::l) :
    B.first R ≤ Q.first R ∧ Q.first R<Q.last R ∧ Q.last R≤endAt R B l := by
  have := g.positive
  induction h generalizing Q with
  | @final X good pos =>
    have : Q=X := by simpa using eq
    subst Q
    rw [endAt]
    have := good.bulky pos
    omega
  | @cons X Y l m pos _ ih =>
    have := m.left.bulky pos
    have := m.junction
    rw [endAt]
    rcases List.mem_cons.mp eq with rfl|tail
    · have := ih (Q:=Y) (by simp)
      omega
    · have := ih tail
      omega

end Sequence
end Group
end
end GSH.Mixed.Geom
