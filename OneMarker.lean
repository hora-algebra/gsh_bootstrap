import GSH.PositiveForm.Bits

/-!
# Two tests, one new letter

Given a nonempty alphabet choose a fixed letter a. Add a single new
letter, written none. Surround the argument with the fixed prefix #a
and with either ## or ###. Both membership tests are in the same star
of a finite language. The last theorem includes the empty alphabet.
-/
set_option autoImplicit false
namespace OneMarker
open GSH GSH.PositiveForm
variable {A : Type}

def inner (w : Word A) : Word (Option A) := w.map some

def dots (b : Bool) : Word (Option A) :=
  if b then [none, none, none] else [none, none]

def ending (b : Bool) (w : Word A) : Word (Option A) :=
  inner w ++ dots b

def frame (x : Option A) (b : Bool) (w : Word A) : Word (Option A) :=
  none :: x :: ending b w

variable (a : A)
def head (w : Word A) : Word (Option A) := none :: some a :: inner w

private theorem strip {u w : Word A} {t : Word (Option A)} {b : Bool}
    (h : inner u ++ t = ending b w) : ∃ v, w = u ++ v ∧ t = ending b v := by
  induction u generalizing w with
  | nil => exact ⟨w,rfl,h⟩
  | cons a u ih =>
    cases w with
    | nil => cases b <;> simp [inner,ending,dots] at h
    | cons c w =>
      have e : a=c ∧ inner u ++ t = ending b w := by simpa [inner,ending] using h
      obtain ⟨v,rfl,r⟩ := ih e.2
      exact ⟨v,by rw [e.1]; rfl,r⟩

variable (D P : List (Word A)) (E B : Bool → List (Word A))

def dictionary : List (Word (Option A)) :=
  D.map inner ++ P.map (head a) ++
   [false,true].flatMap (fun b => (B b).map (ending b) ++ (E b).map (frame (some a) b))

private theorem tokens (v : Word (Option A)) :
    v ∈ dictionary a D P E B ↔
      ((∃ d ∈ D, inner d = v) ∨ (∃ p ∈ P, head a p = v)) ∨
      ∃ b, (∃ q ∈ B b, ending b q = v) ∨ (∃ e ∈ E b, frame (some a) b e = v) := by
  have covers (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  simp only [dictionary,List.mem_append,List.mem_map,List.mem_flatMap,covers,true_and]

abbrev run := @Iter (Option A) (fun v => v ∈ dictionary a D P E B)

private theorem no_lone_dot {w : Word (Option A)} (h : run a D P E B w) : w ≠ [none] := by
  induction h with
  | nil => simp
  | @cons p z hp _ ih =>
    rcases (tokens a D P E B p).mp hp with
      ((⟨d,_,rfl⟩|⟨g,_,rfl⟩)|⟨b,⟨q,_,rfl⟩|⟨e,_,rfl⟩⟩)
    · cases d with
      | nil => exact ih
      | cons => simp [inner]
    · simp [head]
    · cases q <;> cases b <;> simp [inner,ending,dots]
    · simp [frame]

private theorem ends {u w : Word A} {t : Word (Option A)} {j b : Bool}
    (h : ending j u ++ t = ending b w) (rest : run a D P E B t) :
    w = u ∧ j = b := by
  unfold ending at h
  rw [List.append_assoc] at h
  obtain ⟨v,e,k⟩ := strip h
  cases v with
  | nil =>
    have bad := no_lone_dot a D P E B rest
    cases b <;> cases j <;> simp_all [ending,inner,dots]
  | cons => cases j <;> simp [inner,ending,dots] at k

private theorem mid {z : Word (Option A)} (h : run a D P E B z)
    (w : Word A) (b : Bool) (eq : z = ending b w) :
    join (Iter (fun v => v ∈ D)) (fun q => q ∈ B b) w := by
  induction h generalizing w with
  | nil => cases w <;> cases b <;> simp [inner,ending,dots] at eq
  | @cons p u hp rest ih =>
    rcases (tokens a D P E B _).mp hp with
      ((⟨d,hd,rfl⟩|⟨r,_,rfl⟩)|⟨j,⟨q,hq,rfl⟩|⟨e,_,rfl⟩⟩)
    · obtain ⟨v,rfl,hv⟩ := strip eq
      obtain ⟨m,x,hm,hx,rfl⟩ := ih v hv
      exact ⟨d++m,x,.cons hd hm,hx,(List.append_assoc ..).symm⟩
    · cases w <;> cases b <;> simp [head,inner,ending,dots] at eq
    · obtain ⟨rfl,rfl⟩ := ends a D P E B eq rest
      exact ⟨[],_,.nil,hq,rfl⟩
    · cases w <;> cases b <;> simp [frame,inner,ending,dots] at eq

private theorem first {z : Word (Option A)} (h : run a D P E B z)
    (w : Word A) (b : Bool) (eq : z = frame (some a) b w) : side D ⟨E b,P,B b⟩ w := by
  induction h with
  | nil => contradiction
  | @cons p u hp rest ih =>
    rcases (tokens a D P E B _).mp hp with
      ((⟨d,_,rfl⟩|⟨r,hr,rfl⟩)|⟨j,⟨q,_,rfl⟩|⟨e,he,rfl⟩⟩)
    · cases d with
      | nil => exact ih eq
      | cons => simp [frame,inner] at eq
    · obtain ⟨v,rfl,hv⟩ := strip
        (show inner r ++ u = ending b w from (List.cons.inj (List.cons.inj eq).2).2)
      exact .inr ⟨r,v,hr,mid a D P E B rest v b hv,rfl⟩
    · cases q <;> cases j <;> simp [frame,inner,ending,dots] at eq
    · have e' : ending j e ++ u = ending b w := (List.cons.inj (List.cons.inj eq).2).2
      obtain ⟨rfl,rfl⟩ := ends a D P E B e' rest
      exact .inl he

theorem decode (w : Word A) (b : Bool) :
    run a D P E B (frame (some a) b w) ↔ side D ⟨E b,P,B b⟩ w := by
  refine ⟨fun h => first a D P E B h w b rfl,?_⟩
  have one (v : Word (Option A)) (h : v ∈ dictionary a D P E B) : run a D P E B v := by
    simpa using (Iter.cons h (Iter.nil (L:=fun z => z ∈ dictionary a D P E B)))
  rintro (he|⟨p,_,hp,⟨d,q,hd,hq,rfl⟩,rfl⟩)
  · exact one _ ((tokens a D P E B _).mpr (.inr ⟨b,.inr ⟨w,he,rfl⟩⟩))
  · have front := one _ ((tokens a D P E B _).mpr (.inl (.inr ⟨p,hp,rfl⟩)))
    have back := one _ ((tokens a D P E B _).mpr (.inr ⟨b,.inl ⟨q,hq,rfl⟩⟩))
    have middle : run a D P E B (inner d) := by
      induction hd with
      | nil => exact .nil
      | @cons v t hv _ ih =>
        simpa [inner] using ((one _ ((tokens a D P E B _).mpr (.inl (.inl ⟨v,hv,rfl⟩)))).append ih)
    simpa [frame,inner,head,ending] using front.append (middle.append back)

theorem one_new_letter (ha : Listed A) (L : Lang A) (h : Regular L) :
    ∃ (x : Option A) (G : List (Word (Option A))), ∀ w, L w ↔
      Iter (fun v => v ∈ G) (frame x false w) ∧ Iter (fun v => v ∈ G) (frame x true w) := by
  classical
  by_cases nonempty : Nonempty A
  · obtain ⟨a⟩ := nonempty
    obtain ⟨D,P,E,B,ok⟩ := single_intersection ha L h
    refine ⟨some a,dictionary a D P E B,fun w => ?_⟩
    change L w ↔ run a D P E B _ ∧ run a D P E B _
    rw [decode,decode]
    exact (ok w).2
  · by_cases yes : L []
    · refine ⟨none,[[none]],fun w => ?_⟩
      cases w with
      | cons a _ => exact (nonempty ⟨a⟩).elim
      | nil =>
        have power (n : Nat) : Iter ((fun v => v ∈ [[none]]) : Lang (Option A))
            (List.replicate n none) := by
          induction n with
          | zero => exact .nil
          | succ n ih =>
            rw [List.replicate_succ]
            exact .cons (p:=[none]) List.mem_cons_self ih
        exact ⟨fun _ => ⟨power 4,power 5⟩,fun _ => yes⟩
    · refine ⟨none,[],fun w => ?_⟩
      cases w with
      | cons a _ => exact (nonempty ⟨a⟩).elim
      | nil =>
        refine ⟨fun e => (yes e).elim, fun h => ?_⟩
        have nothing {v : Word (Option A)} (hv : Iter (fun u => u ∈ []) v) : v = [] := by
          cases hv with
          | nil => rfl
          | cons hx _ => cases hx
        cases nothing h.left
#check one_new_letter
#print axioms one_new_letter

end OneMarker
