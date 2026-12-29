module

public import GSH.Mixed.Geom.Direct

@[expose] public section

/-!
The two-arm literal projection theorem. The assumptions concern
the raw high arms, the prescribed alignment and the actual list
of intervening pads. The conclusion provides one physical date,
both literal sides, and the exact history of removed turns. It
does not move product stamps or infer their locations from letters.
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

variable {a b n d m n₂ d₂ m₂ : Nat} {l r : List (Run α)}
  {y : Run α → Prior → D}

structure HighMeeting (K : Control R) (w : Word α)
    (n a b n₂ : Nat) : Prop where
  phase : OffsetCovariant R
  left : Incoming K w a
  right : Outgoing K w b
  placed : n≤a
  ordered : a≤b
  pads : Iter R.pad (part w a b)
  long : b+1502*g.base*g.d≤n₂
  live : n₂≤w.length
  coverL : ∃ d m, Bare R w d a m ∧ m+2*g.d≤g.period ∧ d+g.d+m*g.d≤n
  coverR : ∃ d m, Bare R w b d m ∧ m+2*g.d≤g.period ∧ n₂+g.d+m*g.d≤d

namespace HighMeeting
variable (h : HighMeeting K w n a b n₂)
include h

theorem spell (T : Action α M V) (y : Run α → Prior → D) :
    ∃ l p r u v, Join K w l p r a b ∧
      Tape.letters (K.project w T y)=u++part w n a++part w b n₂++v ∧
      Join.contact K w l a=u.length+((a-n:Nat):Int) := by
  obtain ⟨dl,ml,left,short,bounded⟩ := h.coverL
  obtain ⟨dr,mr,right,short₂,bounded₂⟩ := h.coverR
  have := h.long
  have := h.live
  rcases high_join h.phase (by omega) h.ordered h.pads h.left h.right with e|⟨l,r,B,q,z⟩
  · subst b
    obtain ⟨l,r,u,v,same,eq,contact⟩ := direct_spelling h.left h.right left (by omega)
      bounded h.placed right (by omega) bounded₂ (by omega) h.live T y
    exact ⟨l,[],r,u,v,same,eq,contact⟩
  · obtain ⟨u,v,eq,contact⟩ := z.spelling left short bounded h.placed right short₂
      bounded₂ h.long h.live T y
    exact ⟨l,_,r,u,v,z.join,eq,contact⟩

theorem cuts (T : Action α M V) (y : Run α → Prior → D) :
    ∃ i : Nat, ∃ l p r, Join K w l p r a b ∧ Join.contact K w l a=(i:Int) ∧
      i+K.loss w .first l=a ∧ i+K.loss w .first (l++p)=b ∧
      n+ i ≥ a ∧ i+(n₂-b)≤Tape.headAt (K.project w T y) ∧
      part (Tape.letters (K.project w T y)) (i-(a-n)) i = part w n a ∧
      part (Tape.letters (K.project w T y)) i (i+(n₂-b)) = part w b n₂ := by
  obtain ⟨l,p,r,u,v,same,eq,e⟩ := h.spell T y
  have := h.placed
  have := h.ordered
  have := h.long
  have := h.live
  have left := part_length w (x:=n) (y:=a) (by omega)
  have right := part_length w (x:=b) h.live
  let i := u.length+(a-n)
  have e' := same.displacement
  unfold Join.contact at e e'
  refine ⟨i,l,p,r,same,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold i Join.contact;omega
  · unfold i;omega
  · unfold i;omega
  · unfold i;omega
  · rw [Tape.headAt,eq,List.length_append,List.length_append,List.length_append]
    unfold i
    omega
  · rw [eq,part,show i-(a-n)=u.length by unfold i;omega,List.append_assoc,
      List.append_assoc,List.drop_left,show i-u.length=(part w n a).length by unfold i;omega,
      List.take_left]
  · rw [eq,part,List.append_assoc,show i=(u++part w n a).length by rw [List.length_append,left],
      List.drop_left,Nat.add_sub_cancel_left,←right,List.take_left]

end HighMeeting
end
end GSH.Mixed.Geom
