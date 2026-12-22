(** * PnVRocqLib *)

(** ** Constructive Theories *)

Require Import PnV.Prelude.SfLib.
Require Import PnV.Prelude.Notations.
Require Import PnV.Prelude.PnVTacs.
Require Import PnV.Prelude.Prelude.
Require Import PnV.Prelude.ConstructiveFacts.
Require Import PnV.Prelude.X.

Require Import PnV.Control.Category.
Require Import PnV.Control.CFGrammar.
Require Import PnV.Control.Monad.
Require Import PnV.Control.Regex.
Require Import PnV.Control.Traverse.
Require Import PnV.Control.Worklist.

Require Import PnV.Data.Aczel.
Require Import PnV.Data.Automata.
Require Import PnV.Data.HsOrd.
Require Import PnV.Data.BalancedTree.
Require Import PnV.Data.FiniteSet.
Require Import PnV.Data.FiniteMap.
Require Import PnV.Data.Graph.
Require Import PnV.Data.ITree.
Require Import PnV.Data.NumRepr.
Require Import PnV.Data.Vector.

Require Import PnV.Godel.Arith1.
Require Import PnV.Godel.Arith2.
Require Import PnV.Godel.Godel1.
Require Import PnV.Godel.GodelRosser.
Require Import PnV.Godel.Godel2.
Require Import PnV.Godel.ArithLanguage.
Require Import PnV.Godel.FolCoding.
Require Import PnV.Godel.FolSyntaxCoding.
Require Import PnV.Godel.GodelLanguage.
Require Import PnV.Godel.GodelLanguageRosser.
Require Import PnV.Godel.Kleene.
Require Import PnV.Godel.PeanoArith1.
Require Import PnV.Godel.PeanoArith2.
Require Import PnV.Godel.PeanoArith3.
Require Import PnV.Godel.PeanoCertificates.
Require Import PnV.Godel.PeanoRecursion.
Require Import PnV.Godel.PeanoPrograms.
Require Import PnV.Godel.PeanoCoding.
Require Import PnV.Godel.PeanoSyntaxChecking.
Require Import PnV.Godel.PeanoSubstitutionChecking.
Require Import PnV.Godel.PeanoProofRules.
Require Import PnV.Godel.PeanoNumeralProofs.
Require Import PnV.Godel.PeanoNumeralEvaluation.
Require Import PnV.Godel.PeanoQuotedFormulae.
Require Import PnV.Godel.PeanoDerivability.
Require Import PnV.Godel.PeanoLinearArithmetic.
Require Import PnV.Godel.PeanoSchema.
Require Import PnV.Godel.PeanoLanguage.
Require Import PnV.Godel.PeanoSchemaCoding.

Require Import PnV.Logic.PropositionalLogic.
Require Import PnV.Logic.BasicFol.
Require Import PnV.Logic.BasicFol2.
Require Import PnV.Logic.HilbertFol.
Require Import PnV.Logic.ExtraFol.
Require Import PnV.Logic.HilbertFol2.
Require Import PnV.Logic.ProofTheoryFol.
Require Import PnV.Logic.LinearArithmetic.
Require Import PnV.Logic.IntegerFol.
Require Import PnV.Logic.AdvancedFol.
Require Import PnV.Logic.FolEmbedding.
Require Import PnV.Logic.PrimRec.
Require Import PnV.Logic.MuRec.

Require Import PnV.Math.OrderTheory.
Require Import PnV.Math.BooleanAlgebra.
Require Import PnV.Math.DomainTheory.
Require Import PnV.Math.SetTheory.
Require Import PnV.Math.ThN.

Require Import PnV.System.AdvancedPGS.
Require Import PnV.System.ConflictCertificate.
Require Import PnV.System.ActionFidelity.
Require Import PnV.System.BasicITreeTh.
Require Import PnV.System.HOPU.
Require Import PnV.System.HOPUInvariants.
Require Import PnV.System.HOPUSolver.
Require Import PnV.System.Copy.
Require Import PnV.System.CopySolver.
Require Import PnV.System.FolExternal.
Require Import PnV.System.FolFramework.
Require Import PnV.System.FolProofMode.
Require Import PnV.System.FolLiaProofMode.
Require Import PnV.System.SmallLang.
Require Import PnV.System.SmallLangTotal.
Require Import PnV.System.LGS.
Require Import PnV.System.P.
Require Import PnV.System.Lambda1.
Require Import PnV.System.Lang.
Require Import PnV.System.PGS.
Require Import PnV.System.PGSCheckpointExpected.
Require Import PnV.System.PGSCheckpointViability.
Require Import PnV.System.PGSCheckpointLanguage.
Require Import PnV.System.PGSCheckpointDiagnostics.
Require Import PnV.System.TokenTree.
Require Import PnV.System.VerifiedFrontend.
Require Import PnV.System.FrontendDiagnostics.
Require Import PnV.System.FrontendSemantics.
Require Import PnV.System.LinearScan.
Require Import PnV.System.FrontendBackend.
Require Import PnV.System.UTF8.
Require Import PnV.System.ExtendedLexer.
Require Import PnV.System.FrontendFeedback.
Require Import PnV.System.STLC.

(** ** Classical Theories *)

Require Import PnV.Prelude.ClassicalFacts.

Require Import PnV.Logic.ClassicalFol.
Require Import PnV.Logic.ClassicalPropositionalLogic.
Require Import PnV.Logic.ClassicalAdvancedFol.
Require Import PnV.System.ClassicalFolProofMode.
Require Import PnV.Godel.ClassicalGodel.

Require Import PnV.Math.ClassicalSetTheory.
Require Import PnV.Math.ClassicalCardinal.
Require Import PnV.Math.ClassicalDomainTheory.
Require Import PnV.Math.ClassicalTopology.

(** ** Theories with Quotient Types *)

Require Import PnV.Prelude.Quotient.
