module

public import GSH.Compare.Fields

@[expose] public section

/-!
Only a finite record of additional predicate values is needed.
None of these values is indexed by a name in its type.
-/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

structure Flags where
  west : Prop
  east : Prop
  someL : Prop
  noneL : Prop
  someR : Prop
  noneR : Prop

namespace Book
variable {a : Book D E G T} {x y z : Word D E G T} {r : Report D E G}

def ask (a : Book D E G T) (r : Report D E G) (t : T) :=
  ∃ g, group (a.tag t)=some g ∧ exclude r=some g

def flag (a : Book D E G T) (r : Report D E G) (z : Word D E G T) : Flags where
  west := ∀ t, a.ask r t → ∃ v, I v ∧ Close B 110 (one+v) (z (.west t))
  east := ∀ t, a.ask r t → Close B 3 far (z (.east t))
  someL := ∃ t : T, Close a.adr.B 110 (a.adr.book.addr t) (z .home)
  noneL := Close a.adr.B 110 0 (z .home)
  someR := ∃ t : T, Close a.adr.B 3 (a.adr.book.addr t) (z .flip)
  noneR := Close a.adr.B 3 0 (z .void)

namespace near
variable (n : a.near x y z)
include n

theorem left (l : a.L i x) (m : a.tag i=.inl (d,e)) (u : a.passes y 100) (r : Report D E G) :
    A d (first z) ∧ (a.flag r z).west ∧ (a.flag r z).someL := by
  have h := l.initial
  rw [m] at h
  obtain ⟨low,fst,_⟩ := l.low m
  refine ⟨n.initial.lowPass h u.initial,?_,?_⟩
  · intro t _
    obtain ⟨v,p,c⟩ := u (.west t) trivial
    have q := n (.west t)
    rw [low] at q
    exact ⟨v,p,Multiple.loosen (by decide) ((add_left c).trans q)⟩
  · obtain ⟨v,p,c⟩ := u .home trivial
    change v=0 at p
    have q := n .home
    rw [fst] at q
    rw [p] at c
    refine ⟨i,Multiple.loosen (by decide : (100:Int)+2≤110) ?_⟩
    change Close (a.radix .home) _ _ _
    simpa only [Int.add_zero] using (add_left c).trans q

theorem right (l : ∀ s, x s=0) (w : a.Q j y) (m : a.tag j=.inl (d,e)) (r : Report D E G) :
    R e (first z) ∧ (a.flag r z).east ∧ (a.flag r z).someR := by
  have h := w.initial
  rw [m] at h
  obtain ⟨low,fst⟩ := w.low m
  refine ⟨n.initial.rightOnly (fun i => l (.base i)) h,?_,?_⟩
  · intro t _
    have q := n (.east t)
    rw [l,Int.zero_add,low] at q
    exact Multiple.loosen (by decide : (2:Int)≤3) q
  · have q := n .flip
    rw [l,Int.zero_add,fst] at q
    exact ⟨j,Multiple.loosen (by decide : (2:Int)≤3) q⟩


theorem quiet (l : ∀ s, permitted s (x s)) (u : a.passes y 100) (r : Report D E G) :
    F (first z) ∧ (a.flag r z).noneL := by
  refine ⟨n.initial.quietPass (fun i => l (.base i)) u.initial,?_⟩
  obtain ⟨v,p,c⟩ := u .home trivial
  have f : x .home=0 := l .home
  change v=0 at p
  have q := n .home
  rw [f,Int.zero_add] at q
  rw [p] at c
  exact Multiple.loosen (by decide : (100:Int)+2≤110) (c.trans q)

theorem alone (l : ∀ s, x s=0) (w : a.Q j y) (m : a.tag j=.inr g) (r : Report D E G) :
    Z g (first z) ∧ (a.flag r z).noneR := by
  have h := w.initial
  rw [m] at h
  have q := n .void
  rw [l,Int.zero_add,(w.high m).2.2] at q
  exact ⟨n.initial.passive (fun i => l (.base i)) h,
    Multiple.loosen (by decide : (2:Int)≤3) q⟩

theorem unequal_high (l : a.L i x) (m : a.tag i=.inr g)
    (w : a.Q j y) (v : a.tag j=.inr k) (s : i≠j) (q : exclude r=some k) :
    ¬(a.flag r z).west ∧ ¬(a.flag r z).east := by
  have act : a.ask r j := ⟨k,by rw [v];rfl,q⟩
  obtain ⟨lo,hi⟩ := (l.high m).1 j s
  obtain ⟨good,ze,_⟩ := w.high v
  constructor
  · intro h
    obtain ⟨b,u,c⟩ := h j act
    have f := n (.west j)
    rw [lo,Int.zero_add] at f
    exact incompatible_one u good c f (by decide)
  · intro h
    have f := n (.east j)
    rw [hi,ze,Int.zero_add] at f
    exact incompatible (h j act) f (by decide)


theorem unequal_low (l : a.L i x) (m : a.tag i=.inl (d,e))
    (w : a.Q j y) (v : a.tag j=.inl (f,h)) (s : i≠j)
    (al : a.freeL i x) (aw : a.freeR j y) (r : Report D E G) :
    ¬(a.flag r z).someL ∧ ¬(a.flag r z).noneL ∧
    ¬(a.flag r z).someR ∧ ¬(a.flag r z).noneR := by
  obtain ⟨_,u,p⟩ := l.low m
  obtain ⟨_,b⟩ := w.low v
  obtain ⟨r₁,r₂⟩ := aw (by rw [v];rfl)
  have r₃ := al (by rw [m];rfl)
  have a₁ := n .home
  have a₂ := n .void
  have a₃ := n .flip
  rw [u] at a₁
  rw [p] at a₂
  rw [b,Int.add_comm] at a₃
  have c := a.adr.clear_off s r₁ (Multiple.loosen (by decide : (2:Int)≤10) a₁)
  have k := a.adr.clear_off s r₂ (Multiple.loosen (by decide : (2:Int)≤10) a₂)
  have d' := a.adr.clear_off (Ne.symm s) r₃ (Multiple.loosen (by decide : (2:Int)≤10) a₃)
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨t,w⟩
    exact c (some t) (Multiple.loosen (by decide : (110:Int)≤200) w.symm)
  · intro w
    exact c none (Multiple.loosen (by decide : (110:Int)≤200) w.symm)
  · rintro ⟨t,w⟩
    exact d' (some t) (Multiple.loosen (by decide : (3:Int)≤200) w.symm)
  · intro w
    exact k none (Multiple.loosen (by decide : (3:Int)≤200) w.symm)

end near
end Book
end
end GSH.Compare

