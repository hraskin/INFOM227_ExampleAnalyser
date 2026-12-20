package be.unamur.info.infom227.small

import be.unamur.info.infom227.small.analysis.*
import be.unamur.info.infom227.small.ast.{BuiltAstException, Program}
import be.unamur.info.infom227.small.cfg.ProgramPoint
import be.unamur.info.infom227.small.interpreter.VariableType
import org.antlr.v4.runtime.CharStreams

import scala.util.{Failure, Success, Try}

val SUCCESS_ERROR_CODE = 0
val COMPILATION_ERROR_CODE = 1
val FATAL_ERROR_CODE = 2
val UNKNOWN_ACTION_ERROR_CODE = 3

def parseArgument(string: String): Try[VariableType] = {
  string.toIntOption
    .map(i => Success(i: VariableType))
    .orElse(string.toBooleanOption.map(b => Success(b: VariableType)))
    .getOrElse(Failure(new IllegalArgumentException(s"Cannot parse: $string")))
}

def buildAstFromFileName(filename: String): Try[Program] = {
  for {
    charStream <- Try(CharStreams.fromFileName(filename))
    programContext <- cst.parse(charStream)
    program <- ast.build(programContext)
  } yield program
}

def printTitle(title: String, size: Int = 50): Unit = {
  println("=" * size)
  println(" " * ((size - title.length) / 2) ++ title)
  println("=" * size)
}

def printAnalysis[T <: Lattice[T], S <: State[T]](
                                                   analyses: Map[String, (AnalysisState[S], TableObserver[T, S])],
                                                   verbose: Boolean,
                                                   f: String => Unit = _ => {}
                                                 ): Unit = {
  for ((name, (_, observer)) <- analyses) {
    println(s"Analysis for $name:")
    if (verbose) {
      print(observer.table.toString)
    }
    f(name)
  }
}

def handleExit[T](tryResult: Try[T], f: T => Unit): Unit = {
  tryResult match
    case Success(value) =>
      Try(f(value)) match {
        case Success(value) =>
          System.exit(SUCCESS_ERROR_CODE)
        case Failure(exception) =>
          println(s"Fatal error:\n${exception.getMessage}")
          exception.printStackTrace()
          System.exit(FATAL_ERROR_CODE)
      }
    case Failure(exception: BuiltAstException) =>
      println(s"Compilation Error:\n${exception.getMessage}")
      System.exit(COMPILATION_ERROR_CODE)
    case Failure(exception: Throwable) =>
      println(s"Fatal error:\n${exception.getMessage}")
      exception.printStackTrace()
      System.exit(FATAL_ERROR_CODE)
}

@main def main(action: String, file: String, others: String*): Unit = {
  action match {
    case "run" =>
      val tryResult = for {
        arguments <- others.foldRight(Try(List.empty[VariableType])) { (string, acc) =>
          for {
            args <- acc
            arg <- parseArgument(string)
          } yield arg :: args
        }
        program <- buildAstFromFileName(file)
        result <- interpreter.execute(program, "main", arguments)
      } yield result

      handleExit(
        tryResult,
        returnValue => {
          println(returnValue)
        }
      )
    case "interprocedural-interval-analysis" =>
      val tryResult = for {
        program <- buildAstFromFileName(file)
        cfgs = cfg.build(program)
        interproceduralObserver = InterproceduralTableObserver[IntervalAnalysisAbstractValue, TableObserver[IntervalAnalysisAbstractValue, ExtendedIntervalAnalysisAbstractState], InterproceduralAbstractState[ExtendedIntervalAnalysisAbstractState, TableObserver[IntervalAnalysisAbstractValue, ExtendedIntervalAnalysisAbstractState]]]()
        intervalAnalyses <- interproceduralAnalysis(
          InterproceduralIntervalCallGraphAnalysis(
            cfgs,
            (_, _) => Success(TableObserver(table = Table(bottomSymbol = IntervalAnalysisAbstractValue.Bottom.toString)))
          ),
          interproceduralObserver
        )
        finalAnalyses <- cfgsAnalysis(
          cfgs,
          (name, _) => Success(InterproceduralIntervalAnalysis(name, cfgs, intervalAnalyses)),
          (_, _) => Success(TableObserver(table = Table(bottomSymbol = IntervalAnalysisAbstractValue.Bottom.toString)))
        )
        moduleDiagnostics <- cfgsAnalysis(
          cfgs,
          (name, cfg) => finalAnalyses.get(name) match {
            case Some((intervalAnalysis, _)) =>
              Success(IntervalAnalysisInterpreter(cfg, point => intervalAnalysis.abstractStates.get(point).map(s => (v: String) => s(v))))
            case None => Failure(new Exception(s"Interval analysis not found for $name"))
          },
          (_, _) => Success(DummyObserver())
        )
      } yield (intervalAnalyses, interproceduralObserver, moduleDiagnostics)

      handleExit(
        tryResult,
        { case (intervalAnalyses, interproceduralObserver, moduleDiagnostics) =>
          printTitle("Interprocedural Interval Analysis")
          for ((name, observer, analysisState, worklist) <- interproceduralObserver.trace) {
            println(s"Analysis for $name:")
            if (others.contains("-v")) {
              print(observer.table.toString)
              for ((name, functionState) <- analysisState.functions) {
                println(s"> function $name(${functionState.arguments.map(_.toString).mkString(", ")}) -> ${functionState.returnValue}")
                println(s"      Callees: {${functionState.callees.map(_.toString).mkString(", ")}}")
              }
              println(s"> Worklist: {${worklist.mkString(", ")}}")
            }
          }
          println("Signatures:")
          for ((name, functionState) <- intervalAnalyses.functions) {
            println(s"    ${name}(${functionState.arguments.map(_.toString).mkString(", ")}) -> ${functionState.returnValue}")
          }

          println("Diagnostics:")
          for ((name, (analysisState, _)) <- moduleDiagnostics) {
            println(s"  $name:")
            analysisState.abstractStates.get(ProgramPoint.ExitPoint).foreach { s =>
              s.diagnostics.toList.sortBy(_._2).foreach { case (diagnosticType, message) =>
                println(s"    $diagnosticType: $message")
              }
            }
          }
        }
      )
    case action =>
      println(f"Unknown action: $action")
      System.exit(UNKNOWN_ACTION_ERROR_CODE)
  }

}
