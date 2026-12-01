"""Build the two public manuscripts from any working directory."""

from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess


def main():
    source = Path(__file__).resolve().parent
    output = source.parent / "pdf"
    output.mkdir(exist_ok=True)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        for tex in source.glob("*.tex"):
            shutil.copyfile(tex, work / tex.name)
        for engine, name in (("pdflatex", "five-six-column-strips"),
                             ("xelatex", "five-six-column-strips-zh")):
            for _ in range(2):
                run = subprocess.run(
                    [engine, "-interaction=nonstopmode", "-halt-on-error", name + ".tex"],
                    cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if run.returncode:
                    raise RuntimeError(run.stdout.decode("utf-8", errors="replace")[-4500:])
            log = (work / (name + ".log")).read_text(encoding="utf-8", errors="replace")
            for line in log.splitlines():
                if "Overfull " in line or "Missing character" in line:
                    print(line)
            shutil.copyfile(work / (name + ".pdf"), output / (name + ".pdf"))
            print("Built", name + ".pdf")


if __name__ == "__main__":
    main()
