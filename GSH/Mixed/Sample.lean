module

public import GSH.Mixed.Sweep
public import GSH.Mixed.Geom.GridShift

@[expose] public section

/-!
Finite observations sufficient for a grid sample. Expose one
possible near reset and the residue of the next periodic
origin. The near reset itself can be far from the tape end.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape GSH.Mix.Tiles GSH.Mix.Residues
open scoped Classical
noncomputable section
variable {α M D : Type} {d : Nat} {s : GSH.Sites.Scale}

theorem Observable.modulo {S : Int} (pos : 0<S) :
    Observable (fun x : List α => (x.length:Int)%S) := by
  let dig (x : Int) : Fin S.toNat :=
    ⟨(x%S).toNat,by have := Int.emod_lt_of_pos x pos;omega⟩
  have val (x : Int) : ((dig x).val:Int)=x%S :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (Int.ne_of_gt pos))
  let step (_ : α) (i : Fin S.toNat) := dig ((i.val:Int)+1)
  have fold (x : List α) : ((x.foldr step (dig 0)).val:Int)=(x.length:Int)%S := by
    induction x with
    | nil => simpa only [List.foldr_nil,List.length_nil,Int.natCast_zero] using val 0
    | cons a x ih =>
      rw [List.foldr_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
      unfold step
      rw [val]
      exact congr_add (by rw [ih,Int.emod_emod]) rfl
  simpa only [fold] using (foldr (Listed.fin _) (dig 0) step).map
    (fun i => (i.val:Int))

theorem Observable.position {S : Int} (pos : 0<S) :
    Observable (fun t : Tape α M D d => (headAt t:Int)%S) :=
  (modulo pos).via Passes.letters

theorem Marked.position {S : Int} (pos : 0<S) :
    Marked (fun (_ : Tape α M D d) i => (i:Int)%S) :=
  Bilateral.left (Observable.position pos)

namespace Sample
variable (P : Tiling s)

theorem positive : 0<P.program.S :=
  cycle_pos P.program.size.positive P.program.size.long

def ref (o : Int) : List Int → Int
  | [] => o
  | z::_ => z-P.program.lead

abbrev View := Int × Option (Nat × Int)

def sample (x o : Int) : List Int → View
  | [] => (o%P.program.S,none)
  | z::r => ((z-P.program.lead)%P.program.S,
      if z<x+s.g then some ((z-x).toNat,ref P o r % P.program.S) else none)

def display (x : Int) (v : View) : Grid :=
  match v.2 with
  | none => periodic P.program.h (P.N*P.D) v.1
  | some (k,a) => P.program.reset (x+k) (periodic P.program.h (P.N*P.D) a)

theorem period {h p o y : Int} (e : o%span h p=y%span h p) :
    periodic h p o=periodic h p y := by
  funext x
  unfold periodic first
  rw [congr_sub (x:=x) (y:=x) rfl e]

theorem transport {x y : Int} (e : x%P.program.S=y%P.program.S) (v : View) :
    Translate.By (y-x) (display P x v) (display P y v) := by
  have move (z : Int) : Translate.By (y-x)
      (periodic P.program.h (P.N*P.D) z)
      (periodic P.program.h (P.N*P.D) z) := by
    have eq : (z+(y-x))%P.program.S=z%P.program.S := by
      rw [congr_add (x:=z) (y:=z) rfl (congr_sub e.symm (u:=x) (v:=x) rfl)]
      simp

    have m := Translate.periodic_eq P.program.h (P.N*P.D) z (y-x)
    rw [period eq] at m
    exact m
  unfold display
  cases v.2 with
  | none => exact move _
  | some v =>
    obtain ⟨k,a⟩ := v
    have f := Translate.reset_eq P.program (move a) (x+k)
    rw [show x+k+(y-x)=y+k by omega] at f
    exact f

theorem painted (o a x : Int) (r : List Int) (early : x≤a)
    (apart : ∀ z, z∈r → a+s.g≤z) :
    P.program.run o r x=
      periodic P.program.h (P.N*P.D) (ref P o r % P.program.S) x := by
  have eq : periodic P.program.h (P.N*P.D) (ref P o r % P.program.S)=
      periodic P.program.h (P.N*P.D) (ref P o r) :=
    period (Int.emod_emod _ _)
  rw [eq]
  cases r with
  | nil => rfl
  | cons y r =>
    have := apart y (by simp)
    have := P.short
    exact P.program.left (P.program.run_ok _ _) (by omega)

theorem exact_view (o x : Int) (r : List Int)
    (clear : ∀ z, z∈r → x<z)
    (spread : r.Pairwise (fun i j : Int => i+s.g≤j)) :
    P.program.run o r x=display P x (sample P x o r) x := by
  cases r with
  | nil =>
    exact painted P o x x [] (Int.le_refl _) (by simp)
  | cons z r =>
    have e := clear z (by simp)
    by_cases mid : z<x+s.g
    · simp only [sample,ite_eq_left mid,display]
      have := P.nonnegative
      rw [show x+(z-x).toNat=z by omega,Program.run]
      exact P.program.depends
        (painted P o z _ _ (by omega) (List.pairwise_cons.mp spread).1)
        (painted P o z _ _ (by omega) (List.pairwise_cons.mp spread).1)
    · simp only [sample,ite_eq_right mid,display]
      apply painted P o x x (z::r) (Int.le_refl _)
      intro w h
      rcases List.mem_cons.mp h with eq|u
      · omega
      have := (List.pairwise_cons.mp spread).1 _ u
      omega

end Sample
end
end GSH.Mixed.Cold

