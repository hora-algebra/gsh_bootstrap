module

public import GSH.Mixed.Geom.WiredHead

@[expose] public section

/-! A true late visit on the revised episode cannot have
crossed a hard in its preceding omitted piece. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}

variable {P : Type} {t₀ u₀ v₀ w₀ l₀ r₀ z₀ : Wire α M D P g.d}


structure Advance (F : Almanac T R s C L D)
    (v₀ w₀ : Wire α M D P g.d) (l : Geom.Tape α M D g.d) (j k : Nat) : Prop where
  start : History L l
  span : ∃ p, v₀=p++w₀ ∧ History L p ∧ headAt l+headAt p=j+k
  tail : WellFormed L w₀
  cost : Short F (openedTape l v₀) j k 447

theorem Earlier.advance (h : Earlier L t₀ v₀ l i j) (fin : F.Final)
    (text : t₀=r₀++w₀) (wf : WellFormed L r₀) (eq : headAt r₀=i+k)
    (valid : WellFormed L w₀) (view : Viewport F (Wire.bare t₀) (Wire.bare w₀) i k m n)
    (cap : n≤445) (room : j+k<headAt (openedTape l v₀)) :
    Advance F v₀ w₀ l j k := by
  have pos := Nat.pos_of_ne_zero (fun e : k=0 => by have z := view.wide;rw [e,Nat.add_zero] at z;omega)
  obtain ⟨p,cut,shown,reach⟩ := h.cut text wf pos eq
  refine ⟨h.history,⟨p,cut,⟨shown,?_⟩,reach⟩,valid,(view.first fin cap h.revise room).short⟩
  have b : headAt (Wire.bare (cutSeal v₀).1)=headAt (cutSeal v₀).1 := by simp [headAt]
  rw [openedTape,head_advance,b,cut] at room
  exact blank_before (w:=w₀) (by omega)

namespace Advance
variable (h : Advance F v₀ w₀ l j k)
include h

theorem front :
    ∃ r, History L r ∧ openedTape l v₀=openedTape r w₀ ∧ headAt r=j+k := by
  obtain ⟨p,rfl,ok,le⟩ := h.span
  have old : History L (Wire.bare p) := ⟨ok.1.map _,by rw [Wire.bare_seals,ok.2]⟩
  refine ⟨l++Wire.bare p,h.start.next old,?_,?_⟩
  · rw [openedTape,clear ok.2]
    dsimp only
    rw [Wire.bare_append,openedTape,List.append_assoc]
  rw [head_advance]
  simpa only [headAt,Wire.bare_letters] using le


theorem unread : (cutSeal v₀).2=(cutSeal w₀).2 := by
  obtain ⟨_,rfl,ok,_⟩ := h.span
  rw [clear ok.2]

theorem remaining : Wire.external v₀=Wire.external w₀ := by
  obtain ⟨p,rfl,ok,_⟩ := h.span
  have e := Wire.external_count p
  have nil := List.length_eq_zero_iff.mp (e.trans ok.2)
  rw [Wire.external_append,nil,List.nil_append]

theorem readout : Readout F (openedTape l v₀) (Wire.bare w₀) j k := by
  obtain ⟨r,ok,e,le⟩ := h.front
  exact ⟨⟨r,by rw [Wire.cut];exact e,ok,le⟩,h.tail.map _,h.cost⟩

theorem late (fin : F.Final) (last : Boundary.AtLast F) (other : History L r) :
    Late F (openedTape l v₀) (openedTape r w₀) (j+k) (headAt r) := by
  obtain ⟨p,ok,e,le⟩ := h.front
  rw [e,←le]
  exact Late.of_append fin last ok other (h.tail.split.1.map Prod.fst)

end Advance
end
end GSH.Joining
