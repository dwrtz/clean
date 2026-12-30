"""Print the canonical baseline of a graph for independent owner review."""
import sys
from pathlib import Path
from model import Schedule, generate, parse

if __name__=="__main__":
    graph = parse(Path(sys.argv[1]).read_text())
    sys.stdout.buffer.write(generate(graph,[Schedule("plain",1)])[0])
