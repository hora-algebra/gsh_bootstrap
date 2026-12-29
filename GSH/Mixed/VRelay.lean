module

public import GSH.Mixed.Review

@[expose] public section

/-! Transport of an already successful forecast. At resumption
the transferred row is unconditional. Every relevant column is
still tested, including at a terminal, without assumptions about
the applied tests of any fresh competitor. -/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Booklet
open GSH.Pay GSH.Control GSH.Beacon PacketSpec
open scoped Classical
noncomputable section

variable {K Y V : Type} {p : Param} {A : FrameTimes} {T : Beacon.Tables p}
    {B C : Booklet p K Y V} {i j x m n : Nat}

variable {t : Nat}


structure Relay (A : FrameTimes) (T : Beacon.Tables p) (B C : Booklet p K Y V)
    (i x : Nat) : Prop where
  retired : (B.notice i).last≤x
  old : i=0 ∨ B.clock (B.notice i).last + A.near<B.clock (x+1)
  size : B.size=x+C.size
  time : ∀ y, B.clock (x+(y+1))+C.clock 0=C.clock (y+1)+B.clock (x+1)
  heard : (C.notice 0).present
  life : (B.notice i).life≤(C.notice 0).life
  forward : ∀ y, (C.notice (y+1)).present →
    (B.notice (x+(y+1))).present ∧
    (B.kind (x+(y+1))=C.kind (y+1)) ∧
    (B.sign T i (x+(y+1)) → C.sign T 0 (y+1))
  control : (B.request i).pos=x+(C.request 0).pos ∧
    (B.request i).terminal=(C.request 0).terminal ∧
    (B.request i).general=(C.request 0).general

namespace Relay
variable (h : Relay A T B C i x)
include h

theorem confirmed (k : (B.notice i).present) (win : (B.episode A T).Wins i) :
    (C.episode A T).Wins 0 := by
  refine (installed_iff h.heard).mpr ⟨?_,?_,?_⟩
  · have := h.size;have := h.control.1;have := (B.range A T win.toTimely).2;omega
  · intro c
    have z := ((B.precise A T i).mp win.toTimely).2.2.2 (h.control.2.1 ▸ c)
    have m := B.ordered (Nat.le_trans (B.forward i) (Nat.le_trans h.retired (Nat.le_add_right x 1)))
    rw [h.size,Nat.add_assoc] at z
    have := h.time C.size;omega
  rintro (_|y) e pos le clear
  · omega
  obtain ⟨f,u,s⟩ := h.forward y e
  have atY := h.time y
  have atQ := h.time (C.request 0).pos
  have old := B.ordered (Nat.le_trans h.retired (Nat.le_add_right x 1))
  have later := B.ordered (show x+1≤x+(y+1) by omega)
  have yes : ¬B.Hidden A i (x+(y+1)) := by
    rcases h.old with rfl|r
    · simp [Hidden]
    exact fun n => by have := n.2;omega
  have no : ¬B.exempt i (x+(y+1)) := by
    rintro ⟨a,b⟩
    rw [h.control.1,Nat.add_assoc,h.control.2.1,h.control.2.2] at b
    exact clear ⟨u ▸ a,b.imp_right (fun ⟨g,z⟩ => ⟨g,by omega⟩)⟩
  have z := ((separate k).mp win).2.2 _ f
  have claim := Classical.byContradiction fun bad =>
    z.2 ⟨by have := h.retired;omega,h.control.1 ▸ (Nat.add_le_add_left le x),yes,no,bad⟩
  refine ⟨?_,s claim.2⟩
  have e₀ := claim.1
  rw [expires] at e₀
  rw [expires,C.bottom]
  have := h.life
  omega

end Relay
end
end GSH.Mixed.Hot.Booklet
