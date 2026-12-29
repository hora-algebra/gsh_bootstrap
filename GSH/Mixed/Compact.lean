module

public import GSH.Mixed.Flow

@[expose] public section

/-!
Compute all the intervening episodes by a left scan whose state
is a function of the right context. The number of payments and
the number of letters between them are both arbitrary.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A Q I V : Type}

theorem Stroke.listed (q : Listed Q) (i : Listed I) (v : Listed V) :
    Listed (Stroke Q I V) := by
  apply Stages.listed_inj (q.opt.prod (i.prod v)) (fun e => (e.fresh,e.fields,e.charge))
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩
  simp

namespace Round
variable (D : Round A Q I V) (C : Capsule A)

abbrev State (C : Capsule A) (Q I V : Type) := Q × C.Prefix × Option (Stroke Q I V)
abbrev Index (C : Capsule A) (Q I V : Type) := C.State → State C Q I V

theorem index (q : Listed Q) (i : Listed I) (v : Listed V) : Listed (Index C Q I V) :=
  arrows C.small (q.prod (C.functions.prod (Stroke.listed q i v).opt))

def pack (h : Trace A Q I V) : State C Q I V := (h.entry,C.act h.used,h.recent)

def update (r : Index C Q I V) (a : A) (t : C.State) : State C Q I V :=
  let e := r (C.add a t)
  let x := C.step e.2.1 a
  let u := D.step e.1 (C.witness x) (C.applyTo t)
  match u.fresh with
  | none => (e.1,x,some u)
  | some q => (q,C.start,some u)

def machine (x : List A) : Index C Q I V :=
  x.foldl (D.update C) (fun _ => pack C D.initial)

theorem correct (ok : C.Answers (fun x y q => D.step q x y)) (x y : List A) :
    D.machine C x (C.read y)=pack C (D.scan x y) := by
  induction x using snoc generalizing y with
  | nil => rfl
  | append_singleton x a ih =>
    have e : D.machine C (x++[a])=D.update C (D.machine C x) a := by
      unfold machine; rw [List.foldl_append]; rfl

    let p := D.scan x (a::y)
    have left : C.step (C.act p.used) a=C.act (p.used++[a]) := C.run_act _ [a]
    have right : D.step p.entry (C.witness (C.act (p.used++[a]))) (C.applyTo (C.read y))=
        D.step p.entry (p.used++[a]) y :=
      congrFun (ok (congrFun (C.act_witness _) C.nil) (C.on_read y)) p.entry
    rw [e,D.scan_one]
    simp only [update,←Capsule.read_cons,ih,pack,tick]
    rw [show D.scan x (a::y)=p from rfl]
    change _ = pack C (D.tick p a y)
    simp only [tick,pack,left,right]
    cases (D.step p.entry (p.used++[a]) y).fresh <;> rfl

variable {D}
theorem answer_regular (q : Listed Q) (i : Listed I) (v : Listed V)
    (step : Bilateral (fun x y q => D.step q x y)) : Bilateral D.answer := by
  obtain ⟨C,h⟩ := step
  have e : Observable (D.machine C) := Observable.foldl (index C q i v) _ _
  have r : Bilateral (fun x y => D.machine C x (C.read y)) :=
    (Bilateral.left e).two (Bilateral.right (Observable.of_read C)) (fun f y => f y)
  have eq : (fun x y => (D.machine C x (C.read y)).2.2)=D.answer := by
    funext x y
    rw [D.correct C h]; rfl
  rw [←eq]
  exact r.map (fun s => s.2.2)

end Round
end
end GSH.Mixed.Cold
