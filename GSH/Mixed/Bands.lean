module

public import GSH.Mixed.Ticker

@[expose] public section

/-!
An interval of a simultaneous track can be measured by
two extra marks. The labels of the track still see both
contexts of the full word, including all coincident zero
operations before the letter whose tag is counted.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

universe u
variable {A B : Type} {X : Sort u}

theorem Bilateral.via {f : List A → List A → X} {F : List B → List A}
    (h : Bilateral f) (b : Passes F) :
    Bilateral (fun x y => f (F x) (F y)) := by
  obtain ⟨C,r⟩ := h
  obtain ⟨D,q⟩ := b C
  exact ⟨D,fun _ _ _ _ l u => r (q l) (q u)⟩

theorem Tri.via3 {f : List A → X} {a b c : List B → List A}
    (h : Observable f) (pa : Passes a) (pb : Passes b) (pc : Passes c) :
    Tri (fun x y z => f (a x ++ b y ++ c z)) := by
  obtain ⟨C,s⟩ := h
  obtain ⟨L,l⟩ := pa C.capture
  obtain ⟨I,i⟩ := pb C.capture
  obtain ⟨R,r⟩ := pc C
  refine ⟨L.pair (I.pair R),?_⟩
  intro x y z a b c e d g
  simp only [Capsule.pair_read] at e d g
  have left := l (congrArg Prod.fst e)
  have inner := i (congrArg Prod.fst (congrArg Prod.snd d))
  simp only [Capsule.capture_read] at left inner
  have right := r (congrArg Prod.snd (congrArg Prod.snd g))
  dsimp only at right ⊢
  exact s (by rw [C.read_append,C.read_append,Capsule.act_append,Capsule.act_append,
    left,inner,right])

def band (i : List A → A → List A → List B) :
    List A → List A → List A → List B
  | _,[],_ => []
  | p,a::t,y => i p a (t++y) ++ band i (p++[a]) t y

def flag (v : Bool) (x : List A) : List (Bool × A) := x.map fun a => (v,a)

def trim (i : List A → A → List A → List B)
    (p : List (Bool × A)) (a : Bool × A) (t : List (Bool × A)) :=
  if a.1 then i (p.map Prod.snd) a.2 (t.map Prod.snd) else []

@[simp] theorem flag_map (x : List A) (b : Bool) : (flag b x).map Prod.snd=x := by
  simp [flag,Function.comp_def]

variable (i : List A → A → List A → List B)

theorem trace_skip (p t : List (Bool × A)) (x : List A) :
    traceAt (trim i) p (flag false x ++ t)=traceAt (trim i) (p++flag false x) t := by
  induction x generalizing p with
  | nil => simp [flag]
  | cons a x ih =>
    change traceAt _ _ ((false,a) :: (flag false x ++ t))=_
    rw [traceAt]
    simpa only [trim,Bool.false_eq_true,ite_false,List.nil_append,flag,List.map_cons,
      List.append_assoc,List.singleton_append] using ih (p++[(false,a)])

theorem trace_done (p : List (Bool × A)) (x : List A) :
    traceAt (trim i) p (flag false x)=[] := by
  simpa only [List.append_nil,traceAt] using trace_skip i p [] x


theorem trace_band (p : List (Bool × A)) (x y : List A) :
    traceAt (trim i) p (flag true x ++ flag false y)=band i (p.map Prod.snd) x y := by
  induction x generalizing p with
  | nil => exact trace_done i p y
  | cons a x ih =>
    change traceAt _ _ ((true,a)::(flag true x++flag false y))=_
    rw [traceAt,band,ih]
    simp [trim]

theorem tri_band {i : List A → A → List A → List B} {f : List B → X}
    (h : Bilateral (fun p t a => i p a t)) (m : Observable f) :
    Tri (fun x y z => f (band i x y z)) := by
  have p : Passes (trace (trim i)) := by
    apply Passes.all_marks
    exact (h.via (Passes.letter Prod.snd)).map
      (fun r (a : Bool × A) => if a.1 then r a.2 else [])
  have test := Tri.via3 (m.via p) (Passes.letter (fun a => (false,a)))
    (Passes.letter (fun a => (true,a))) (Passes.letter (fun a => (false,a)))
  change Tri (fun x y z => f (trace (trim i) (flag false x++flag true y++flag false z))) at test
  simpa only [trace,List.append_assoc,trace_skip,trace_band,List.nil_append,flag_map] using test

end
end GSH.Mixed.Cold
