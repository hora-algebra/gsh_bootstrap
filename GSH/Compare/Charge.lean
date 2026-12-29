module

public import GSH.Compare.Checks

@[expose] public section

/-!
Losses in all post-core comparisons together. The tested
exposure group and the address costs need only known totals.
In particular they are determined before the auxiliary choices.
-/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

namespace Book
variable {a : Book D E G T} {x y z : Word D E G T} {r : Report D E G}

open Pack Mix
variable {c : Card D E G}

def costly (a : Book D E G T) (z : Word D E G T) (i : T) :=
  group (a.tag i)=none ∧
   (a.adr.banned i (z .home-a.adr.book.addr i) ∨
    a.adr.banned i (z .void-a.adr.book.addr i) ∨
    a.adr.banned i (z .flip-a.adr.book.addr i))

theorem cost (a : Book D E G T) (z : Word D E G T) :
    Mix.Small (a.costly z) 6 :=
  ((a.adr.cost (z .home)).or ((a.adr.cost (z .void)).or (a.adr.cost (z .flip)))).implies
    fun _ h => h.2

theorem pay (l : a.L i x) (w : a.Q i y) (total : valSum x y=z)
    (f : ¬a.costly z i) : a.freeL i x ∧ a.freeR i y := by
  cases u : a.tag i with
  | inr g =>
    simp [freeL,freeR,u,group]
  | inl p =>
    obtain ⟨d,e⟩ := p
    obtain ⟨_,m,n⟩ := l.low u
    obtain ⟨_,q⟩ := w.low u
    have z₁ : z .home-a.adr.book.addr i=y .home := by
      rw [←total,valSum,m];omega
    have z₂ : z .void-a.adr.book.addr i=y .void := by
      rw [←total,valSum,n];omega
    have z₃ : z .flip-a.adr.book.addr i=x .flip := by
      rw [←total,valSum,q];omega
    unfold costly at f
    rw [z₁,z₂,z₃] at f
    exact ⟨fun h b => f ⟨h,Or.inr (Or.inr b)⟩,
      fun h => ⟨fun b => f ⟨h,Or.inl b⟩, fun b => f ⟨h,Or.inr (Or.inl b)⟩⟩⟩

theorem free_high (v : a.tag i=.inr g) :
    a.freeL i x ∧ a.freeR i y := by simp [freeL,freeR,v,group]

theorem rare_high (v : a.tag i=.inr g) (z : Word D E G T) : ¬a.costly z i :=
  fun h => by have e := h.1;rw [v] at e;cases e

theorem reserve_low (v : a.tag i=.inl (d,e)) (r : Report D E G) :
    reserved (a.tag i) r := by simp [reserved,v,group]

theorem Selected.serve (p : a.Selected (a.tag i) r z c) (good : a.ok z)
    (e : reserved (a.tag i) r) (f : ¬a.costly z i) :
    ∃ x y, a.L i x ∧ a.Q i y ∧ valSum x y=z ∧
      a.acceptsL i c r x ∧ a.acceptsR i c r y ∧ a.freeL i x ∧ a.freeR i y := by
  obtain ⟨x,y,l,w,q,u,v⟩ := p.offer good e
  exact ⟨x,y,l,w,q,u,v,pay l w q f⟩
end Book
end
end GSH.Compare

