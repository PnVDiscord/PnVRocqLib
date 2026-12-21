Require Export Stdlib.micromega.Lia.
Require Import PnV.Prelude.Notations.
Require Export PnV.Prelude.SfLib.

Tactic Notation "rewrite*" uconstr( t ) "by" uconstr ( H_EQ ) :=
  let lhs := fresh "lhs" in
  let EQ := fresh "EQ" in
  set (lhs := t) in |- *;
  pose proof H_EQ as EQ;
  match type of EQ with
  | ?X = ?Y => change (lhs = Y) in EQ; rewrite -> EQ; clear EQ; subst lhs
  end.

Tactic Notation "find" simple_intropattern( p ) "by" uconstr( H ) :=
  unshelve hexploit H; [eauto .. | intros p].

Tactic Notation "find*" simple_intropattern( p ) "by" uconstr( H ) :=
  hexploit H; [eauto .. | intros p].

Module Tac_obtain_private.

Definition _Tag (cnt : nat) : Set :=
  unit.

#[universes(template), projections(primitive)]
Record _TaggedLock (tag : nat) (A : Type) : Type :=
  _mkTaggedLock { _unTaggedLock : A } as lock.

#[global] Arguments _mkTaggedLock {tag} {A}.
#[global] Arguments _unTaggedLock {tag} {A} lock.

Ltac new_tag_cnt :=
  let TAG_cnt := fresh "TAG_cnt" in
  refine (let TAG_cnt : _Tag 0 := tt in _);
  clearbody TAG_cnt.

Ltac load arg :=
  let Shelf := fresh "Shelf" in
  match goal with
  | [ TAG_cnt : _Tag ?n |- _ ] =>
    refine (let Shelf : _TaggedLock n _ := _mkTaggedLock arg in _);
    change (_Tag (S n)) in TAG_cnt
  end.

Ltac free_all :=
  repeat (
    match goal with
    | [ Shelf : _TaggedLock _ _ |- _ ] => subst Shelf
    end
  );
  repeat (
    match goal with
    | [ TAG_cnt : _Tag _ |- _ ] => clear TAG_cnt
    end
  ).

Ltac isSort A :=
  lazymatch A with
  | Set => idtac
  | Type => idtac
  | Prop => idtac
  | SProp => idtac
  | _ => fail
  end.

Ltac unify_arg_type expected actual :=
  first
  [ unify expected actual
  | isSort expected;
    isSort actual
  ].

Ltac all_consumed idx :=
  match goal with
  | [ TAG_cnt : _Tag ?total |- _ ] => constr_eq idx total
  end.

Ltac xapply idx prf :=
  lazymatch type of prf with
  | forall x : ?A, _ =>
    first
    [ lazymatch goal with
      | [ Shelf := @_mkTaggedLock _ ?A' ?arg : _TaggedLock idx _ |- _ ] =>
        tryif is_evar A then fail else unify_arg_type A A';
        xapply constr:(S idx) (prf arg)
      end
    | let prf' := open_constr:(prf _) in
      xapply idx prf'
    | lazymatch goal with
      | [ Shelf := @_mkTaggedLock _ ?A' ?arg : _TaggedLock idx _ |- _ ] =>
        unify_arg_type A A';
        xapply constr:(S idx) (prf arg)
      end
    ]
  | let _ := _ in _ =>
    let T := type of prf in
    let T' := eval cbv zeta in T in
    xapply idx constr:(prf : T')
  | ?T =>
    tryif all_consumed idx then (
      let _RET_ := fresh "_RET_" in
      epose proof (_RET_ := prf);
      revert _RET_
    ) else (
      xapply_hidden idx prf T
    )
  end
with xapply_hidden idx prf T :=
  first
  [ lazymatch T with
    | ?P <-> ?Q =>
      lazymatch goal with
      | [ Shelf := @_mkTaggedLock _ ?A' _ : _TaggedLock idx _ |- _ ] =>
        first
        [ unify P A'; xapply idx constr:(@proj1 (P -> Q) (Q -> P) prf)
        | unify Q A'; xapply idx constr:(@proj2 (P -> Q) (Q -> P) prf)
        | xapply idx constr:(@proj1 (P -> Q) (Q -> P) prf)
        | xapply idx constr:(@proj2 (P -> Q) (Q -> P) prf)
        ]
      end
    | ?L /\ ?R =>
      first
      [ xapply idx constr:(@proj1 L R prf)
      | xapply idx constr:(@proj2 L R prf)
      ]
    end
  | let T' := eval red in T in
    tryif constr_eq T T' then
      fail
    else
      xapply idx constr:(prf : T')
  | let T' := eval hnf in T in
    tryif constr_eq T T' then
      fail
    else
      xapply idx constr:(prf : T')
  | fail 1 "obtain: not all supplied arguments were consumed"
  ].

Ltac prepare func :=
  unshelve (
    let func := open_constr:(func) in
    tryif xapply constr:(0) func then shelve
    else fail "obtain: cannot feed the supplied arguments, in the given order, to" func
  );
  free_all.

Ltac last :=
  first
  [ typeclasses eauto
  | congruence
  | tauto
  | lia
  | eauto
  ].

Ltac infer_premise :=
  lazymatch goal with
  | [ |- ?T ] =>
    let S := type of T in
    lazymatch S with
    | Prop => last
    | _ => idtac
    end
  end.

Ltac fire func :=
  prepare func;
  [ infer_premise..
  | idtac
  ].

End Tac_obtain_private.

Tactic Notation "obtain" simple_intropattern( ret ) "with" "*" "by" uconstr( func ) :=
  find* ret by func.

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) uconstr( arg10 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.load arg10; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) uconstr( arg10 ) uconstr( arg11 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.load arg10; Tac_obtain_private.load arg11; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) uconstr( arg10 ) uconstr( arg11 ) uconstr( arg12 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.load arg10; Tac_obtain_private.load arg11; Tac_obtain_private.load arg12; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) uconstr( arg10 ) uconstr( arg11 ) uconstr( arg12 ) uconstr( arg13 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.load arg10; Tac_obtain_private.load arg11; Tac_obtain_private.load arg12; Tac_obtain_private.load arg13; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) uconstr( arg10 ) uconstr( arg11 ) uconstr( arg12 ) uconstr( arg13 ) uconstr( arg14 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.load arg10; Tac_obtain_private.load arg11; Tac_obtain_private.load arg12; Tac_obtain_private.load arg13; Tac_obtain_private.load arg14; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) uconstr( arg10 ) uconstr( arg11 ) uconstr( arg12 ) uconstr( arg13 ) uconstr( arg14 ) uconstr( arg15 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.load arg10; Tac_obtain_private.load arg11; Tac_obtain_private.load arg12; Tac_obtain_private.load arg13; Tac_obtain_private.load arg14; Tac_obtain_private.load arg15; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) uconstr( arg10 ) uconstr( arg11 ) uconstr( arg12 ) uconstr( arg13 ) uconstr( arg14 ) uconstr( arg15 ) uconstr( arg16 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.load arg10; Tac_obtain_private.load arg11; Tac_obtain_private.load arg12; Tac_obtain_private.load arg13; Tac_obtain_private.load arg14; Tac_obtain_private.load arg15; Tac_obtain_private.load arg16; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) uconstr( arg10 ) uconstr( arg11 ) uconstr( arg12 ) uconstr( arg13 ) uconstr( arg14 ) uconstr( arg15 ) uconstr( arg16 ) uconstr( arg17 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.load arg10; Tac_obtain_private.load arg11; Tac_obtain_private.load arg12; Tac_obtain_private.load arg13; Tac_obtain_private.load arg14; Tac_obtain_private.load arg15; Tac_obtain_private.load arg16; Tac_obtain_private.load arg17; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) uconstr( arg10 ) uconstr( arg11 ) uconstr( arg12 ) uconstr( arg13 ) uconstr( arg14 ) uconstr( arg15 ) uconstr( arg16 ) uconstr( arg17 ) uconstr( arg18 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.load arg10; Tac_obtain_private.load arg11; Tac_obtain_private.load arg12; Tac_obtain_private.load arg13; Tac_obtain_private.load arg14; Tac_obtain_private.load arg15; Tac_obtain_private.load arg16; Tac_obtain_private.load arg17; Tac_obtain_private.load arg18; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Tactic Notation "obtain" simple_intropattern( ret ) "with" uconstr( arg1 ) uconstr( arg2 ) uconstr( arg3 ) uconstr( arg4 ) uconstr( arg5 ) uconstr( arg6 ) uconstr( arg7 ) uconstr( arg8 ) uconstr( arg9 ) uconstr( arg10 ) uconstr( arg11 ) uconstr( arg12 ) uconstr( arg13 ) uconstr( arg14 ) uconstr( arg15 ) uconstr( arg16 ) uconstr( arg17 ) uconstr( arg18 ) uconstr( arg19 ) "by" uconstr( func ) :=
  Tac_obtain_private.new_tag_cnt; Tac_obtain_private.load arg1; Tac_obtain_private.load arg2; Tac_obtain_private.load arg3; Tac_obtain_private.load arg4; Tac_obtain_private.load arg5; Tac_obtain_private.load arg6; Tac_obtain_private.load arg7; Tac_obtain_private.load arg8; Tac_obtain_private.load arg9; Tac_obtain_private.load arg10; Tac_obtain_private.load arg11; Tac_obtain_private.load arg12; Tac_obtain_private.load arg13; Tac_obtain_private.load arg14; Tac_obtain_private.load arg15; Tac_obtain_private.load arg16; Tac_obtain_private.load arg17; Tac_obtain_private.load arg18; Tac_obtain_private.load arg19; Tac_obtain_private.fire func; [Tac_obtain_private.last.. | intros ret].

Module Tac_rewrite_prj_private.

Ltac last n prf :=
  lazymatch n with
  | O => prf
  | S _ => fail "rewrite_prj: conjunction index out of bounds"
  end.

Ltac select n prf :=
  lazymatch n with
  | O => fail "rewrite_prj: indices start at 1"
  | S ?k =>
    let T := type of prf in
    lazymatch T with
    | _ <-> _ => last k prf
    | ?P /\ ?Q =>
      lazymatch k with
      | O => constr:(@proj1 P Q prf)
      | S _ => select k constr:(@proj2 P Q prf)
      end
    | forall x : ?A, _ =>
      let x := fresh "x" in
      constr:(fun x : A => ltac:(let p := select n constr:(prf x) in exact p))
    | _ =>
      match T with
      | _ => let T' := eval red in T in select n constr:(prf : T')
      | _ => last k prf
      end
    end
  | _ => fail "rewrite_prj: expected a positive natural number"
  end.
End Tac_rewrite_prj_private.

Tactic Notation "rewrite_prj" constr( n ) constr( prf ) :=
  let p := Tac_rewrite_prj_private.select n prf in rewrite p.

Tactic Notation "rewrite_prj" constr( n ) constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  let p := Tac_rewrite_prj_private.select n prf in rewrite p in hs.

Tactic Notation "rewrite_prj" constr( n ) constr( prf ) "in" "*" :=
  let p := Tac_rewrite_prj_private.select n prf in rewrite p in *.

Tactic Notation "rewrite_prj" constr( n ) "->" constr( prf ) :=
  let p := Tac_rewrite_prj_private.select n prf in rewrite -> p.

Tactic Notation "rewrite_prj" constr( n ) "->" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  let p := Tac_rewrite_prj_private.select n prf in rewrite -> p in hs.

Tactic Notation "rewrite_prj" constr( n ) "->" constr( prf ) "in" "*" :=
  let p := Tac_rewrite_prj_private.select n prf in rewrite -> p in *.

Tactic Notation "rewrite_prj" constr( n ) "<-" constr( prf ) :=
  let p := Tac_rewrite_prj_private.select n prf in rewrite <- p.

Tactic Notation "rewrite_prj" constr( n ) "<-" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  let p := Tac_rewrite_prj_private.select n prf in rewrite <- p in hs.

Tactic Notation "rewrite_prj" constr( n ) "<-" constr( prf ) "in" "*" :=
  let p := Tac_rewrite_prj_private.select n prf in rewrite <- p in *.

Tactic Notation "rewrite_prj1" constr( prf ) :=
  rewrite_prj 1 prf.

Tactic Notation "rewrite_prj1" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 1 prf in hs.

Tactic Notation "rewrite_prj1" constr( prf ) "in" "*" :=
  rewrite_prj 1 prf in *.

Tactic Notation "rewrite_prj1" "->" constr( prf ) :=
  rewrite_prj 1 -> prf.

Tactic Notation "rewrite_prj1" "->" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 1 -> prf in hs.

Tactic Notation "rewrite_prj1" "->" constr( prf ) "in" "*" :=
  rewrite_prj 1 -> prf in *.

Tactic Notation "rewrite_prj1" "<-" constr( prf ) :=
  rewrite_prj 1 <- prf.

Tactic Notation "rewrite_prj1" "<-" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 1 <- prf in hs.

Tactic Notation "rewrite_prj1" "<-" constr( prf ) "in" "*" :=
  rewrite_prj 1 <- prf in *.

Tactic Notation "rewrite_prj2" constr( prf ) :=
  rewrite_prj 2 prf.

Tactic Notation "rewrite_prj2" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 2 prf in hs.

Tactic Notation "rewrite_prj2" constr( prf ) "in" "*" :=
  rewrite_prj 2 prf in *.

Tactic Notation "rewrite_prj2" "->" constr( prf ) :=
  rewrite_prj 2 -> prf.

Tactic Notation "rewrite_prj2" "->" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 2 -> prf in hs.

Tactic Notation "rewrite_prj2" "->" constr( prf ) "in" "*" :=
  rewrite_prj 2 -> prf in *.

Tactic Notation "rewrite_prj2" "<-" constr( prf ) :=
  rewrite_prj 2 <- prf.

Tactic Notation "rewrite_prj2" "<-" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 2 <- prf in hs.

Tactic Notation "rewrite_prj2" "<-" constr( prf ) "in" "*" :=
  rewrite_prj 2 <- prf in *.

Tactic Notation "rewrite_prj3" constr( prf ) :=
  rewrite_prj 3 prf.

Tactic Notation "rewrite_prj3" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 3 prf in hs.

Tactic Notation "rewrite_prj3" constr( prf ) "in" "*" :=
  rewrite_prj 3 prf in *.

Tactic Notation "rewrite_prj3" "->" constr( prf ) :=
  rewrite_prj 3 -> prf.

Tactic Notation "rewrite_prj3" "->" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 3 -> prf in hs.

Tactic Notation "rewrite_prj3" "->" constr( prf ) "in" "*" :=
  rewrite_prj 3 -> prf in *.

Tactic Notation "rewrite_prj3" "<-" constr( prf ) :=
  rewrite_prj 3 <- prf.

Tactic Notation "rewrite_prj3" "<-" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 3 <- prf in hs.

Tactic Notation "rewrite_prj3" "<-" constr( prf ) "in" "*" :=
  rewrite_prj 3 <- prf in *.

Tactic Notation "rewrite_prj4" constr( prf ) :=
  rewrite_prj 4 prf.

Tactic Notation "rewrite_prj4" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 4 prf in hs.

Tactic Notation "rewrite_prj4" constr( prf ) "in" "*" :=
  rewrite_prj 4 prf in *.

Tactic Notation "rewrite_prj4" "->" constr( prf ) :=
  rewrite_prj 4 -> prf.

Tactic Notation "rewrite_prj4" "->" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 4 -> prf in hs.

Tactic Notation "rewrite_prj4" "->" constr( prf ) "in" "*" :=
  rewrite_prj 4 -> prf in *.

Tactic Notation "rewrite_prj4" "<-" constr( prf ) :=
  rewrite_prj 4 <- prf.

Tactic Notation "rewrite_prj4" "<-" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 4 <- prf in hs.

Tactic Notation "rewrite_prj4" "<-" constr( prf ) "in" "*" :=
  rewrite_prj 4 <- prf in *.

Tactic Notation "rewrite_prj5" constr( prf ) :=
  rewrite_prj 5 prf.

Tactic Notation "rewrite_prj5" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 5 prf in hs.

Tactic Notation "rewrite_prj5" constr( prf ) "in" "*" :=
  rewrite_prj 5 prf in *.

Tactic Notation "rewrite_prj5" "->" constr( prf ) :=
  rewrite_prj 5 -> prf.

Tactic Notation "rewrite_prj5" "->" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 5 -> prf in hs.

Tactic Notation "rewrite_prj5" "->" constr( prf ) "in" "*" :=
  rewrite_prj 5 -> prf in *.

Tactic Notation "rewrite_prj5" "<-" constr( prf ) :=
  rewrite_prj 5 <- prf.

Tactic Notation "rewrite_prj5" "<-" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 5 <- prf in hs.

Tactic Notation "rewrite_prj5" "<-" constr( prf ) "in" "*" :=
  rewrite_prj 5 <- prf in *.

Tactic Notation "rewrite_prj6" constr( prf ) :=
  rewrite_prj 6 prf.

Tactic Notation "rewrite_prj6" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 6 prf in hs.

Tactic Notation "rewrite_prj6" constr( prf ) "in" "*" :=
  rewrite_prj 6 prf in *.

Tactic Notation "rewrite_prj6" "->" constr( prf ) :=
  rewrite_prj 6 -> prf.

Tactic Notation "rewrite_prj6" "->" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 6 -> prf in hs.

Tactic Notation "rewrite_prj6" "->" constr( prf ) "in" "*" :=
  rewrite_prj 6 -> prf in *.

Tactic Notation "rewrite_prj6" "<-" constr( prf ) :=
  rewrite_prj 6 <- prf.

Tactic Notation "rewrite_prj6" "<-" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 6 <- prf in hs.

Tactic Notation "rewrite_prj6" "<-" constr( prf ) "in" "*" :=
  rewrite_prj 6 <- prf in *.

Tactic Notation "rewrite_prj7" constr( prf ) :=
  rewrite_prj 7 prf.

Tactic Notation "rewrite_prj7" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 7 prf in hs.

Tactic Notation "rewrite_prj7" constr( prf ) "in" "*" :=
  rewrite_prj 7 prf in *.

Tactic Notation "rewrite_prj7" "->" constr( prf ) :=
  rewrite_prj 7 -> prf.

Tactic Notation "rewrite_prj7" "->" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 7 -> prf in hs.

Tactic Notation "rewrite_prj7" "->" constr( prf ) "in" "*" :=
  rewrite_prj 7 -> prf in *.

Tactic Notation "rewrite_prj7" "<-" constr( prf ) :=
  rewrite_prj 7 <- prf.

Tactic Notation "rewrite_prj7" "<-" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 7 <- prf in hs.

Tactic Notation "rewrite_prj7" "<-" constr( prf ) "in" "*" :=
  rewrite_prj 7 <- prf in *.

Tactic Notation "rewrite_prj8" constr( prf ) :=
  rewrite_prj 8 prf.

Tactic Notation "rewrite_prj8" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 8 prf in hs.

Tactic Notation "rewrite_prj8" constr( prf ) "in" "*" :=
  rewrite_prj 8 prf in *.

Tactic Notation "rewrite_prj8" "->" constr( prf ) :=
  rewrite_prj 8 -> prf.

Tactic Notation "rewrite_prj8" "->" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 8 -> prf in hs.

Tactic Notation "rewrite_prj8" "->" constr( prf ) "in" "*" :=
  rewrite_prj 8 -> prf in *.

Tactic Notation "rewrite_prj8" "<-" constr( prf ) :=
  rewrite_prj 8 <- prf.

Tactic Notation "rewrite_prj8" "<-" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 8 <- prf in hs.

Tactic Notation "rewrite_prj8" "<-" constr( prf ) "in" "*" :=
  rewrite_prj 8 <- prf in *.

Tactic Notation "rewrite_prj9" constr( prf ) :=
  rewrite_prj 9 prf.

Tactic Notation "rewrite_prj9" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 9 prf in hs.

Tactic Notation "rewrite_prj9" constr( prf ) "in" "*" :=
  rewrite_prj 9 prf in *.

Tactic Notation "rewrite_prj9" "->" constr( prf ) :=
  rewrite_prj 9 -> prf.

Tactic Notation "rewrite_prj9" "->" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 9 -> prf in hs.

Tactic Notation "rewrite_prj9" "->" constr( prf ) "in" "*" :=
  rewrite_prj 9 -> prf in *.

Tactic Notation "rewrite_prj9" "<-" constr( prf ) :=
  rewrite_prj 9 <- prf.

Tactic Notation "rewrite_prj9" "<-" constr( prf ) "in" ne_hyp_list_sep( hs, "," ) :=
  rewrite_prj 9 <- prf in hs.

Tactic Notation "rewrite_prj9" "<-" constr( prf ) "in" "*" :=
  rewrite_prj 9 <- prf in *.

(** Splits `IN : L.In x [a1; ...; an]` over a literal list into one goal for each element equal to `x`. *)
Tactic Notation "enumerate_membership" hyp( IN ) :=
  simpl in IN; repeat destruct IN as [IN | IN]; try contradiction; inv IN.
