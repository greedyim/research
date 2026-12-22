# Adding a result

The collection is organized by mathematical question. Give an unrelated result the next unused family number, even if it is in a new discipline. A companion proof, algorithm or consequence of an existing result gets the next letter in that family. A translation or correction keeps the same paper identifier.

## Start a paper

From the repository root, use Python 3.12. For instance, the following creates a local draft for a second family.

```sh
python tools/new_paper.py 0002-A short-name "Title of the next paper"
```

The command writes a source skeleton, a citation README and a provisional metadata entry under preprints. It leaves the public catalogue unchanged. Fill in the date, contribution, prior work, theorem or conjecture, proof, dependencies and evidence. State what the novelty claim compares against and which exact assumptions matter. If an argument breaks, record the gap and its effect on dependent papers.

1. Edit build/source/main.tex, the included sections, references.bib and README.md. Run the pdfLaTeX and BibTeX commands in the paper README. The template omits the author name in the document, PDF metadata and paper citation.
2. Add reproducible checks under verification followed by the family number when relevant. Keep formal proof status separate from numerical tests. Include the toolchain and reproduction commands for a formal proof.
3. Fill in the generated entry.json, then move its data into catalogue.json. For a new family append the object to the outer list. For a companion append only the paper object to the existing family's papers list. Remove the staging entry once merged.
4. Record the change in history.md and check whether the featured result in README.md should change. Translations and extra notes may go under translations.
5. Regenerate the map and overview and check them using the commands below.

```sh
python -m pip install -r tools/requirements.txt
python tools/catalogue.py
python tools/catalogue.py --check
```

The catalogue build checks unique identifiers, file locations, metadata and cycles in paper dependencies. For a standard-library-only run, use `python tools/catalogue.py --markdown-only --check`. A byte-for-byte PDF check uses the same ReportLab and font versions as the build. For Greek omega, set MATH_OVERVIEW_FONT to the path of DejaVuSans.ttf if it is outside the standard Debian font directory. Without the font, the overview spells out omega. Use English text in overview fields and inspect the PDF for any new mathematical symbols.

## Versions and public release

Keep a stable paper ID. Record revisions by date and version. Preserve earlier public versions in tags or separate version directories and link them in the paper README. For a withdrawal, retain the old version, explain the gap prominently, and update all affected entries. Cite the paper version, not the whole repository.

For each new version, check the citations and update the release record. Add permanent URLs only after they exist. The build and scaffolding commands do not commit, upload, send messages or create a public repository.
