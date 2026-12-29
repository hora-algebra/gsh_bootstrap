module

public import GSH.Mixed.Expires

@[expose] public section

/-!
Only current and later columns can veto an installed residual.
This formula is also used when comparing starts with equal command.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Booklet
open GSH.Pay GSH.Control GSH.Beacon PacketSpec
open scoped Classical
noncomputable section

variable {K Y V : Type} {p : Param} {A : FrameTimes} {T : Beacon.Tables p}
    {B C : Booklet p K Y V} {i j x m n : Nat}


theorem bottom (B : Booklet p K Y V) : (B.notice 0).last=0 := B.plain 0 B.installed

theorem installed_iff (a : (B.notice 0).present) :
    (B.episode A T).Wins 0 ↔
      (B.request 0).pos≤B.size ∧
      ((B.request 0).terminal → B.clock (B.size+1)≤B.clock 0+A.terminal) ∧
      ∀ j, (B.notice j).present → 0<j → j≤(B.request 0).pos → ¬ B.exempt 0 j →
        ¬B.expires 0 j ∧ B.sign T 0 j := by
  rw [separate a,Rest,Episode.Qualified,B.precise,B.bottom]
  have e : (B.episode A T).role 0=Role.old := B.kind_zero
  constructor
  · rintro ⟨_,⟨⟨_,hits,_,term⟩,_⟩,c⟩
    refine ⟨hits,term,fun j b lo hi u => Classical.byContradiction fun no => ?_⟩
    apply (c j b).2
    rw [FutureRefusal,Hidden,B.bottom,B.kind_zero]
    exact ⟨lo,hi,by simp,u,no⟩
  rintro ⟨hits,term,w⟩
  refine ⟨fun _ _ r => Nat.not_lt_zero _ r.1,
    ⟨⟨Nat.zero_le _,hits,by simp,term⟩,by rw [e];simp⟩,fun j b => ?_⟩

  rw [WeakRefusal,WeakNear,B.kind_zero,FutureRefusal,B.bottom]
  exact ⟨by simp,fun ⟨l,u,_,q,x⟩ => x (w j b l u q)⟩

structure Aligned (B C : Booklet p K Y V) : Prop where
  notice : B.notice=C.notice
  size : B.size=C.size
  beat : ∀ i, B.clock i+C.clock 0=C.clock i+B.clock 0

theorem Match.align (a : Match B C 0)
    (b : B.notice 0=C.notice 0)
    (x : B.clock 0=B.clock 1) (y : C.clock 0=C.clock 1) : Aligned B C := by
  refine ⟨funext fun i => ?_,by simpa using a.size,?_⟩
  · cases i
    · exact b
    simpa using a.notice _ (Nat.succ_pos _)
  rintro (_|i)
  · omega
  rw [x,y]
  simpa using a.time (i+1) (Nat.succ_pos _)

namespace Aligned
variable (h : Aligned B C)
include h

theorem late (i j n : Nat) : B.clock i≤B.clock j+n ↔ C.clock i≤C.clock j+n := by
  have := h.beat i
  have := h.beat j
  omega

theorem sync (i j : Nat) : B.clock i=B.clock j ↔ C.clock i=C.clock j := by
  have := h.beat i
  have := h.beat j
  omega

theorem owner (a : (B.notice 0).present)
    (pos : (B.request 0).pos=(C.request 0).pos)
    (term : (B.request 0).terminal=(C.request 0).terminal)
    (gen : (B.request 0).general=(C.request 0).general) :
    (B.episode A T).Wins 0 ↔ (C.episode A T).Wins 0 := by
  have t : (C.notice 0).present := by rw [←h.notice];exact a
  rw [installed_iff a,installed_iff t]
  simp only [exempt,expires,sign,kind,h.size,h.notice,pos,term,gen,Nat.not_lt,h.late,h.sync]

end Aligned
end
end GSH.Mixed.Hot.Booklet
