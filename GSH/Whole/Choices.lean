module

public import GSH.Whole.Reduction

@[expose] public section

set_option autoImplicit false
namespace GSH.Whole
open GSH.Avoider GSH.Pay GSH.Mixed GSH.Mixed.Trial
open scoped Classical
noncomputable section

variable {A V I K S N M : Type} {g : RawScale} {R : Raw A g}
    {w u z : Word A} {a : Region}
    {T : Action A M V} {E : Engine N K S M V}
    {root : Word A → Cursor K S}

abbrev Choices (A V : Type) := V → Trial.Cut A → Prop
namespace Choices
variable {low high : Choices A V} {value : V → Word A → V}

def Low (choose : Choices A V) (R : Raw A g) : Prop :=
  ∀ w a, (R.layout w).Offers (.low a) →
    ∀ x, ∃ c, choose x c ∧ c.word=w ∧ c.place R (.low a)

def High (choose : Choices A V) (R : Raw A g) : Prop :=
  ∀ w a, (R.layout w).Offers (.high a) →
    ∀ x, ∃ c, choose x c ∧ c.word=w ∧ c.place R (.high a)

def Joins (l r : Choices A V) (R : Raw A g) (value : V → Word A → V) : Prop :=
  ∀ {x y c d}, l x c → r y d → ∀ {z w : Word A}, 0<w.length →
    Iter R.pad z → Trial.East R d w → value x (c.join z w)=value y (d.apply w)

abbrev Names (low high : Choices A V) :=
  {u : V × Trial.Cut A // low u.1 u.2 ∨ high u.1 u.2}

def menu (low high : Choices A V) : Menu A V (Names low high) :=
  ⟨fun i => i.val.2,fun i => i.val.1⟩

theorem available (l : low.Low R) (h : high.High R) :
    (menu low high).Available R := by
  intro w a slot x
  cases a with
  | low b =>
    obtain ⟨c,ok,e,yes⟩ := l w b slot x
    exact ⟨⟨(x,c),.inl ok⟩,e,rfl,yes⟩
  | high b =>
    obtain ⟨c,ok,e,yes⟩ := h w b slot x
    exact ⟨⟨(x,c),.inr ok⟩,e,rfl,yes⟩

theorem rooted (l : low.Low R) (h : high.High R)
    (slope : ∀ w, E.remaining (root w).state=T.prod w) (valid : E.Valid T)
    (evaluate : ∀ x w, E.answer T ((root w).atValue x)=value x w)
    (ll : low.Joins low R value) (lh : low.Joins high R value)
    (hl : high.Joins low R value) (hh : high.Joins high R value) :
    Rooted T := by
  refine ⟨_,_,_,_,_,R,menu low high,root,E,slope,valid,available l h,?_⟩
  rintro ⟨⟨x,c⟩,a⟩ ⟨⟨y,d⟩,b⟩ z w pos pads view
  rw [evaluate,evaluate]
  rcases a with a|a <;> rcases b with b|b
  · exact ll a b pos pads view
  · exact lh a b pos pads view
  · exact hl a b pos pads view
  · exact hh a b pos pads view

end Choices

end
end GSH.Whole
