module

public import GSH.Ordinary.Displacements
public import GSH.Stages.Assembly

@[expose] public section

/-!
The concrete chronology for a unit-scale trial. At the A module no
certificate is needed. At level i+1, derive the alphabet from published
widths strictly before this level. No bound depending on a later position
or on the number of tags of the current level is in that alphabet.
-/

set_option autoImplicit false
namespace GSH.Ordinary
open High Stages
variable {n k : Nat} {τ : Int} {A E : Type}

def fullScale (p : Parts (n+1)) (k : Nat) (tp : 0<τ) : Scale τ k where
  w := fun j => if h : j<n+1 then (p ⟨j,h⟩).width else 1
  pos := by intro j; split; exact Part.positive _; exact Int.zero_lt_one
  tp := tp

def preview (i : Fin (n+1)) (p : History i) (k : Nat) (tp : 0<τ) : Scale τ k where
  w := fun j => if h : j<i.val then (p ⟨j,by omega⟩ h).width else 1
  pos := by intro j; split; exact Part.positive _; exact Int.zero_lt_one
  tp := tp

theorem full_width (p : Parts (n+1)) (k : Nat) (tp : 0<τ) (i : Fin (n+1)) :
    (fullScale p k tp).w i.val=(p i).width := by
  simp [fullScale,i.isLt]

noncomputable def limit (a : Scale τ k) : Nat → Int
| 0 => 0
| j+1 => period a.init (a.lev j)

theorem previous (a : Parts (n+1)) (k : Nat) (tp : 0<τ) (j : Fin n) :
    limit (preview j.succ (past a j.succ) k tp) j.succ.val =
      ((fullScale a k tp).lev (j.val+1)).d := by
  let b := preview j.succ (past a j.succ) k tp
  let g := fullScale a k tp
  have w (i : Nat) (h : i≤j.val) : b.w i=g.w i := by
    have lt : i<j.val+1 := by omega
    have upper : i<n+1 := by omega
    simp [b,g,preview,fullScale,past,lt,upper]
  obtain ⟨u,v⟩ := Scale.early w
  change period b.init (b.lev j.val)=(g.lev (j.val+1)).d
  rw [u,v,(g.step j.val).period_eq]

abbrev primary (n : Nat) (E : Type) (_i : Fin (n+1)) := Fin n × E

def data (n : Nat) (A : Type) (k : Nat) (tp : 0<τ) : Demand (n+1) :=
  fun i h => { w : Word A // w.length ≤ (limit (preview i h k tp) i.val).toNat }

theorem data_listed (n : Nat) (a : Listed A) (k : Nat) (tp : 0<τ) :
    ∀ i h, Listed (data n A k tp i h) := by
  intro i h
  obtain ⟨l,all⟩ := a
  let m := (limit (preview i h k tp) i.val).toNat
  have r : Mix.Small (fun w : Word A => w.length≤m) (boundedWords l m).length :=
    ⟨_,Nat.le_refl _,fun _ bound => mem_boundedWords all bound⟩
  obtain ⟨u,_,cover⟩ := r.inverse (r:=fun _ : data n A k tp i h => True) Subtype.val
    (fun y _ => y.property) (fun _ _ _ _ eq => Subtype.ext eq)
  exact ⟨u,fun y => cover y trivial⟩

def family (i : Fin (n+1)) (h : Fin n) : Family n :=
  if e : i.val=0 then ⟨h,false⟩ else ⟨⟨i.val-1,by omega⟩,true⟩

def stage (f : Family n) : Fin (n+1) :=
  if f.late then f.h.succ else 0

theorem family_A (h : Fin n) : family 0 h=⟨h,false⟩ := rfl
theorem family_P (h j : Fin n) : family h.succ j=⟨h,true⟩ := by
  simp [family]

theorem family_stage (f : Family n) : family (stage f) f.h=f := by
  rcases f with ⟨h,e⟩
  cases e
  · exact family_A _
  · exact family_P _ _

theorem family_index (i : Fin (n+1)) (h : Fin n) :
    i.val≤(family i h).h.val+1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Nat.zero_le _
  · rw [family_P];exact Nat.le_refl _

theorem cert_available (p : Parts (n+1)) (k : Nat) (tp : 0<τ) (f : Family n) (w : Word A)
    (ok : f.late=true → (w.length:Int)<((fullScale p k tp).lev (f.h.val+1)).d) :
    ∃ b : data n A k tp (stage f) (past p (stage f)), f.late=true → b.val=w := by
  by_cases late : f.late=true
  · have le := ok late
    have h : stage f=f.h.succ := by simp [stage,late]
    refine ⟨⟨w,?_⟩,fun _ => rfl⟩
    rw [h,previous]
    omega
  · exact ⟨⟨[],Nat.zero_le _⟩,fun e => False.elim (late e)⟩

end GSH.Ordinary
