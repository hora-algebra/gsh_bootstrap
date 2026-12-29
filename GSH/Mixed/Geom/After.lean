module

public import GSH.Mixed.Geom.PanelEnd

@[expose] public section

/-!
An active output has no residual explicit stamp. A subsequent
unshortened step is literally unmarked through its own output.
Neither assertion assumes anything about a pending mark stamped
at the very beginning of the active interval.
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

open Tape
namespace Tape
variable {d : Nat}

theorem scan_fresh (T : Action α M V) (e : Option M) (u : Word α) (pos : 0<u.length) :
    (scan T e (plain u : Tape α M D d)).2=none := by
  cases u with
  | nil => contradiction
  | cons a u => exact lastGap_plain T u

theorem frame_ending (T : Action α M V) {l : Tape α M D d} {f : Frame α M D d}
    (pos : 0<f.writing.length) (naked : f.terminal=none) :
    lastGap T (l++f.emit) = none := by
  rw [Frame.emit,Frame.interior,naked,Frame.place,List.append_nil,←List.append_assoc,
    ←List.append_assoc,lastGap_append,lastGap_append,scan_fresh _ _ _ pos]
  rfl

theorem after_plain (T : Action α M V) (a : α) {t u z : Tape α M D d}
    {v : Word α} {r : Word (Decorated α M)}
    (text : t=u++z) (gap : lastGap T u=none)
    (eq : decorated T z=v.map (fun x => (x,none)) ++ r)
    (inside : i<v.length) :
    base T a t (headAt u+i)=(line a v i,none) := by
  rw [base,text,decorated_append,gap,List.getElem?_append_right
    (by rw [decorated_length];unfold headAt;omega),decorated_length,
    show headAt u+i-(letters u).length=i by unfold headAt;omega]
  change ((decorated T z)[i]?).getD _=_
  rw [eq,List.getElem?_append_left (by simpa using inside),
    List.getElem?_map,List.getElem?_eq_getElem inside]
  simp [line,List.getElem?_eq_getElem inside]

end Tape

namespace Panel
variable (B : Panel K w T t)

theorem final_gap (active : B.frame.kind≠.passive) :
    Tape.lastGap T (B.left++B.frame.emit)=none := by
  have := (B.ready.pure active).1
  have := K.scales
  have := g.positive
  exact frame_ending _ (by omega) (B.ready.active active).2.2.2

theorem prefix_size : headAt (B.left++B.frame.emit)=B.stop := by
  simp only [headAt,letters_append,List.length_append,Frame.letters_emit]
  rfl

end Panel

namespace Run.Ready
variable (h : F.Ready K w p) (clear : (F.plan K w p).del K=0)
include clear

theorem straight (T : Action α M V) (x : D) :
    let f := F.frame K w p T x
    f.emit=[f.opening]++plain f.writing++[f.closing] := by
  have off : (F.plan K w p).stamp K=false := by simp [Plan.stamp,clear]
  have no : (F.plan K w p).extra K=false := by simp [Plan.extra,clear]
  simp [Frame.emit,Frame.interior,Frame.before,frame,initial,terminal,off,no,Frame.place]

include h

theorem same_edge : F.eraseEnd K w p=F.input R p := by rw [h.erase_length,clear]; simp

theorem step_plain (T : Action α M V) (y : Run α → Prior → D) :
    decorated T (K.step w T y p F) =
      (part w p.out (F.output K w p)).map (fun x => (x,none)) := by
  have e := h.retained_part (T:=T) (y:=y F p)
  rw [h.same_edge clear] at e
  have bounds := h.early
  have split := part_append w bounds.1 (Nat.le_trans bounds.2.1 bounds.2.2.1)
  rw [←split,List.map_append,Control.step,straight clear,decorated_append,lastGap_plain,
    decorated_plain,e]
  have eq (f : Frame α M D g.d) :
      (scan T none ([f.opening]++plain f.writing++[f.closing])).1 =
        f.writing.map (fun x => (x,none)) := by
    rw [List.append_assoc]
    change (scan T none (plain f.writing++[f.closing])).1=_
    rw [scan_append]
    simp only [Frame.closing,scan,List.append_nil]
    exact decorated_plain T _
  rw [eq]

theorem step_delay (T : Action α M V) (y : Run α → Prior → D) (v : Tape α M D g.d) :
    delay (K.step w T y p F++v) = F.output K w p - p.out := by
  have := h.early
  have := h.within
  have := h.same_edge clear
  have e := h.retained_part (T:=T) (y:=y F p)
  rw [Control.step,List.append_assoc,delay_plain,delay_frame,←e,
    part_length w (by omega),part_length w (by omega)]
  omega

end Run.Ready
end
end GSH.Mixed.Geom
