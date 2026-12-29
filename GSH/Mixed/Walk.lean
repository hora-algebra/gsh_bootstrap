module

public import GSH.Mixed.Wire
public import GSH.Mixed.Geom.Frames

@[expose] public section

/-!
Through the first seal the numerical action is independent of
every extra assignment. A subsequent continuation is read in
the state installed there. Whole-transition powers of ordinary
blocks have the period chosen on the unassigned alphabet.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Interface
open Geom Avoider
noncomputable section

variable {α M V I D P : Type} {d : Nat}
variable {q : Inquiry (Symbol α M D d) I V}
variable {c : q.Reader} (H : Interface c P) (T : Action α M V)
variable {t u : Wire α M D P d}

theorem plain (z : c.Display) (h : Tape.seals t=0) :
    H.walk T z t=c.pass T z t.bare := by
  induction t generalizing z with
  | nil => rfl
  | cons a t ih =>
    rw [Tape.seals_cons] at h
    have e : a.isSeal=false := by cases b : a.isSeal <;> simp_all
    rw [walk_cons,H.undone T _ e,ih _ (by omega)]
    rfl

theorem sealed (z : c.Display) (h : Tape.seals t=0)
    {i : Fin (3*d+1)} {k : Kind} {u : D × P} (yes : k.hard) :
    H.walk T z (t++[.output i k u])=
      (H.reset i k u.1 u.2,(c.pass T z (t++[.output i k u] : Wire α M D P d).bare).2) := by
  rw [walk_append,H.plain T _ h,Wire.bare_append,c.pass_append]
  simp [walk_cons,tick,replace,yes]
  rfl

theorem through (z : c.Display) (h : Tape.Through t) :
    (H.walk T z t).2=(c.pass T z t.bare).2 ∧
    ∀ y, (H.walk T z t).1=(H.walk T y t).1 := by
  obtain ⟨p,i,k,u,rfl,a,b⟩ := h
  simp only [H.sealed T _ a b]
  exact ⟨trivial,fun _ => trivial⟩

theorem first (z : c.Display) (w : Wire α M D P d) :
    (H.walk T z (Tape.cutSeal w).1).2=
      (c.pass T z (Tape.cutSeal w.bare).1).2 := by
  rw [Wire.cut]
  rcases Tape.through_or_clear w with h|h
  · exact (H.through T z h).1
  · rw [Tape.noSeal h]
    exact congrArg Prod.snd (H.plain T z h)

theorem affine (s : c.C.Prefix) (t : Wire α M D P d) (x y : V) :
    H.walk T (s,T.plus x y) t =
      ((H.walk T (s,y) t).1,T.plus (T.act x (Tape.prod T t)) (H.walk T (s,y) t).2) := by
  induction t generalizing s x y with
  | nil => simp [Tape.prod,T.id]
  | cons a t ih =>
    have e : (a.mapPayload Prod.fst).value T=a.value T := by cases a <;> rfl
    simp only [walk_cons,tick,Inquiry.Reader.move,T.distrib,T.assoc,Tape.prod,e]
    exact (ih _ _ _).trans (by rw [T.action])

theorem finite (hv : Listed V) (z : c.Display) : Observable (H.walk T z) :=
  Observable.foldl (c.displays hv) _ _

theorem power (Y : Cycle c.Display) (z : c.Display) (p v : Wire α M D P d)
    (b : Word α) {n m w : Nat}
    (dn : Y.start≤n) (dm : Y.start≤m) (div : Y.step ∣ w) (r : n%w=m%w) :
    H.walk T z (p++Tape.plain (power b n)++v)=
      H.walk T z (p++Tape.plain (power b m)++v) := by
  rw [Inquiry.Reader.repeats,Inquiry.Reader.repeats]
  exact Y.block _ _ _ _ _ dn dm div r

end
end GSH.Mixed.Cold.Interface
